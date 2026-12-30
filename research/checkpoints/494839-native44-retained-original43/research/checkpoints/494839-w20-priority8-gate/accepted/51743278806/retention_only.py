#!/usr/bin/env python3
"""Retain three original ZIPs; inspect only the compact selected archive once."""
import base64, hashlib, json, math, os, pathlib, shutil, stat, tarfile
import subprocess, sys, urllib.error, urllib.parse, urllib.request, zipfile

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

def git_read(record):
    return git_blob({key:record[key] for key in ("bytes","sha256","git_blob")})

def byte_pin(value):
    return {key:value[key] for key in ("bytes","sha256")}

def original_json(record, destination):
    raw=git_read(record)
    retain(destination,raw)
    return json.loads(raw)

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

def authenticate_receipts(raws,cfg,prior_objects,prior_costs):
    selected=set(B["selected_keys"]); foundation=set(prior_objects); counts=B["expected_counts"]
    need(len(selected)==counts["selected_modules"] and len(foundation)==counts["preserved_foundations"] and not selected&foundation,
         "selected/foundation scope differs")
    need(cfg["source_files"]==B["selected_source_files"]
         and cfg["projects"]==B["selected_projects"]
         and set(cfg["expected_existing143_sha256"])==foundation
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
    for relative,record in B["selected_source_files"].items():
        module=relative[5:-5].replace("/",".")
        need(verify["source_modules_sha256"][module]==record["sha256"],
             "canonical selected source hash differs: "+module)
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
    prior=B["prior_unreplayed"]; reused=set(prior["reuse_modules"]); fresh=selected-reused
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
         and len(bound["foundation_output_files"])==counts["old_foundation_outputs"]
         and len(bound["receipt_authenticated_unselected_keys"])==7,
         "raw actual ledger lineage differs")
    need(set(bound["authenticated_foundation_objects"])==set(prior_costs)==foundation
         and set(bound["prior_object_resources"])==foundation
         and set(bound["unchanged_foundation_object_resources"])==foundation
         and prebuild["prior_foundation_object_resources"]==resource["prior_foundation_object_resources"]==
             bound["prior_object_resources"],"prior143 identity/resource set differs")
    for module,record in prior_objects.items():
        wanted={key:record[key] for key in
                ("actual_object_key","source_sha256","olean_sha256","trace_sha256")}
        need(bound["authenticated_foundation_objects"][module]==wanted,
             "prior foundation identity differs: "+module)
        for field in ("prior_object_resources","unchanged_foundation_object_resources"):
            current=bound[field][module]
            need(current["original_cost_record"]==prior_costs[module]
                 and current["known_same_object_compile_replay_seconds"]==
                     prior_costs[module]["known_same_object_compile_replay_seconds"]
                 and current["actual_object_key"]==record["actual_object_key"],
                 "original143 resource record changed: "+module)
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
    need(set(current_costs)==selected,"current selected resource records absent")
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
             and current["original_unreplayed_object_resource"]==before
             and current["recognized_prior_compile_seconds"]==prior_seconds
             and current["recognized_current_compile_replay_seconds"]==resource["module_totals_seconds"][module]
             and math.isclose(current["known_same_object_compile_replay_seconds"],
                              prior_seconds+observed,rel_tol=1e-12,abs_tol=1e-9)
             and current["known_same_object_compile_replay_seconds"]<=1200
             and current["no_historical_cost_reset"] is True,
             "same-object compilation/replay resource lineage differs: "+module)
    retain("RESOURCE_LINEAGE.json",encoded({
        "schema":"p196-success-original-resource-lineage-v1",
        "prior143_records_preserved_exactly":True,
        "prior143_pin":B["prior_foundation"]["object_resources"],
        "current_selected_records":current_costs,
        "failed_source_cost_history":bound["failed_source_cost_history"],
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
                  "prior_object_resources","prior_unreplayed_object_resources","unreplayed_reused_objects"):
        need(original_bound[field]==bound[field],"original pre-report identity/resource field differs: "+field)
    history=json.loads(read("evidence/w20-partial-retry-failed-source-history.json"))
    need(history["modules"]==bound["failed_source_cost_history"]
         and history["source_commit"]==B["prior_unreplayed"]["source_commit"]
         and history["run_id"]==B["prior_unreplayed"]["run_id"]
         and history["canonical_started"] is False
         and pin(read("evidence/w20-partial-retry-failed-source-history.json"))["sha256"]==
             bound["partial_retry_failed_source_history_sha256"],
         "historical failed-source record differs")
    prior=B["prior_unreplayed"]
    need(json.loads(read("evidence/w20-partial-retry-prior-resource.json"))["source_commit"]==
             prior["source_commit"],"historical unreplayed resource source differs")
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
    return identity,cache,toolchain

def inspect_compact(path,index,inventory,raws,old_ledger_raw,toolchain):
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
    compressed=ROOT/"compact-accepted-lake.tar.zst"
    with compressed.open("xb") as target,zipfile.ZipFile(path) as archive,archive.open("lake.tar.zst") as stream:
        shutil.copyfileobj(stream,target,1<<20)
    # This is the only inner archive reader in the retention program.
    # The full closure archive is never handed to a decompressor.
    seen={};key_bytes={};ledger_raw=None
    key_names={".lake/build/lib/lean/"+module.replace(".","/")+suffix
               for module in selected for suffix in (".olean",".trace")}
    process=subprocess.Popen(["zstd","-q","-d","-c",str(compressed)],
                             stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    try:
        with tarfile.open(fileobj=process.stdout,mode="r|") as tar:
            for member in tar:
                safe(member.name)
                need(member.isfile() and member.name in expected and member.name not in seen,
                     "unexpected compact inner member")
                record=expected[member.name]
                need(member.size==record["bytes"] and member.mode==record["source_mode"],
                     "compact inner size/mode differs")
                stream=tar.extractfile(member)
                need(stream is not None,"compact inner member unreadable")
                digest=hashlib.sha256();count=0;pieces=[]
                with stream:
                    for block in iter(lambda:stream.read(1<<20),b""):
                        count+=len(block)
                        need(count<=record["bytes"],"compact inner member exceeds bound")
                        digest.update(block)
                        if member.name in key_names or member.name==cache["ledger"]:
                            pieces.append(block)
                found={"bytes":count,"sha256":digest.hexdigest()}
                need(found==byte_pin(record),"compact original payload hash differs")
                seen[member.name]=found
                if member.name in key_names:
                    key_bytes[member.name]=b"".join(pieces)
                if member.name==cache["ledger"]:
                    ledger_raw=b"".join(pieces)
        trailing=process.stdout.read(1<<20)
        need(not trailing.strip(b"\0") and not process.stdout.read(1),
             "unexpected compact trailing tar bytes")
        stderr=process.stderr.read(1<<20)
        need(process.wait(timeout=120)==0 and set(seen)==set(expected),
             "compact stream/member set incomplete")
    except BaseException:
        process.kill();process.wait();raise
    finally:
        process.stdout.close();process.stderr.close()
    need(ledger_raw is not None and byte_pin(pin(ledger_raw))==byte_pin(schema["ledger_file"]),
         "actual compact saved ledger absent or changed")
    old=json.loads(old_ledger_raw);ledger=json.loads(ledger_raw)
    need(isinstance(old,dict) and isinstance(ledger,dict)
         and len(old)==counts["old_ledger_entries"] and len(ledger)==counts["new_ledger_entries"]
         and set(ledger)-set(old)==selected and set(old)<=set(ledger)
         and all(ledger[module]==key for module,key in old.items()),
         "actual saved ledger does not preserve exact original entries plus selected keys")
    objects={}
    for module in sorted(selected):
        stem=".lake/build/lib/lean/"+module.replace(".","/")
        olean=key_bytes[stem+".olean"];trace=key_bytes[stem+".trace"]
        digest=hashlib.sha256(toolchain.encode("utf-8"))
        digest.update(olean);digest.update(trace)
        key=digest.hexdigest();record=B["selected_objects"][module]
        need(key==record["accepted_key"]==B["selected_keys"][module]==ledger.get(module)
             and hashlib.sha256(olean).hexdigest()==record["olean_sha256"]
             and hashlib.sha256(trace).hexdigest()==record["trace_sha256"],
             "actual compact object/trace bytes do not match canonical key: "+module)
        source="lean/"+module.replace(".","/")+".lean"
        objects[module]={"actual_object_key":key,"source_sha256":B["selected_source_files"][source]["sha256"],
                         "olean_sha256":record["olean_sha256"],"trace_sha256":record["trace_sha256"],
                         **{suffix:seen[stem+suffix] for suffix in (".olean",".ilean",".trace")}}
    retain("actual-ledger.json",ledger_raw)
    retain("COMPACT_FILE_AUTHENTICATION.json",encoded({
        "schema":"p196-original-compact-payload-authentication-v1",
        "status":"ACTUAL_SELECTED_BYTES_AND_LEDGER_AUTHENTICATED",
        "selected_objects":objects,"actual_inner_files":seen,
        "actual_saved_ledger":pin(ledger_raw),"old_saved_ledger":B["prior_foundation"]["ledger"],
        "old_entries_preserved":counts["old_ledger_entries"],
        "new_canonical_entries":B["selected_keys"],"inner_stream_passes":1,
        "full_closure_inner_opened":False,"decompressor_stderr":stderr.decode("utf-8",errors="replace"),
        "compiler_invoked":False,"replay_invoked":False,"cache_installed":False,"live_ledger_modified":False}))
    return objects,seen,ledger


def finish_inspection(cfg,raws,bound,prebuild,resource,prior_objects,prior_costs,
                      closure_identity,closure_cache,selected_objects,compact_seen,ledger):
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
    for module,record in B["prior_unreplayed"]["objects"].items():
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
                 for module in foundation),"inherited143 evidence changed during composition")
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
        "selected_object_keys_recomputed_from_original_bytes":True,"selected_compact_inner_passes":1,
        "foundation_object_keys_recomputed":False,
        "full_closure_inner_opened":False,"full_closure_inner_bytes_rehashed":False,
        "full_closure_original_label":closure_identity["status"],
        "prior_foundation_authentication":B["prior_foundation"]["authentication"],
        "prior143_resource_records_preserved_exactly":True,
        "current_selected_resource_records":bound["current_object_resource_costs"],
        "historical_failed_source_costs_kept_separate":True,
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
        "schema":"p196-original-success-artifact-retention-v1",
        "status":("ORIGINAL_SUCCESS_BYTES_RETAINED_AND_COMPACT_AUTHENTICATED" if summary is not None
                  else "ORIGINAL_SUCCESS_BYTES_RETAINED_DETAIL_INSPECTION_FAILED"),
        "original_source_commit":B["source_commit"],"original_receipt_commit":B["receipt_commit"],
        "original_run_id":B["original_run_id"],"original_job_id":B["original_job_id"],
        "retention_job_source":os.environ["GITHUB_SHA"],"retention_job_run_id":os.environ["GITHUB_RUN_ID"],
        "original_conclusion":"success","files":dict(sorted(FILES.items())),
        "retention_root":B["retention_root"],"inspection_scope":B["inspection_scope"],
        "compact_authentication_passed":summary is not None,"inspection_error":inspection_error,
        "full_closure_inner_opened":False,"full_closure_inner_bytes_rehashed":False,
        "compiler_invoked":False,"replay_invoked":False,"cache_installed":False,
        "live_ledger_modified":False,"ref_mutated":False,"acceptance_inferred_from_partial_label":False}
    retain("RETENTION.json",encoded(root_record))
    elements=[]
    for index,(name,record) in enumerate(sorted(FILES.items()),1):
        raw=OUT.joinpath(*safe(name).parts).read_bytes()
        upload_blob(raw,record)
        elements.append({"path":B["retention_root"]+"/"+name,"mode":"100644",
                         "type":"blob","sha":record["git_blob"]})
        if index%20==0:
            print("Authenticated Git blob readbacks:",index,flush=True)
    print(json.dumps({"status":"ALL_BLOBS_UPLOADED_AND_READBACK_VERIFIED_BEFORE_TREE_PUBLICATION",
                      "retention_pin":FILES["RETENTION.json"],"file_count":len(FILES),
                      "retention_root":B["retention_root"],"parent":B["receipt_commit"],
                      "base_tree":B["receipt_tree"]},sort_keys=True),flush=True)
    tree=api("/git/trees","POST",{"base_tree":B["receipt_tree"],"tree":elements})["sha"]
    retained_tree=subtree(tree,B["retention_root"])
    need(retained_tree is not None,"created retention tree absent")
    response=api("/git/trees/"+retained_tree+"?recursive=1")
    need(response.get("truncated") is False,"retention tree readback truncated")
    actual={row["path"]:row for row in response["tree"] if row["type"]=="blob"}
    need(set(actual)==set(FILES),"retention file set differs")
    for name,record in FILES.items():
        need(actual[name]["sha"]==record["git_blob"] and actual[name]["size"]==record["bytes"]
             and actual[name]["mode"]=="100644","retention tree blob differs")
    commit=api("/git/commits","POST",{
        "message":"[skip ci] Retain original successful artifacts "+str(B["original_run_id"]),
        "tree":tree,"parents":[B["receipt_commit"]]})["sha"]
    readback=api("/git/commits/"+commit)
    need(readback["tree"]["sha"]==tree
         and [parent["sha"] for parent in readback["parents"]]==[B["receipt_commit"]],
         "unreferenced retention commit readback differs")
    result={
        "status":"UNREFERENCED_ORIGINAL_RETENTION_COMMIT_CREATED",
        "commit":commit,"tree":tree,"parent":B["receipt_commit"],"root":B["retention_root"],
        "retention_pin":FILES["RETENTION.json"],"file_count":len(FILES),
        "compact_authentication_passed":summary is not None,"inspection_error":inspection_error,
        "key_receipts":{name:record for name,record in FILES.items()
            if name in ("AUTHENTICATION.json","OBJECT_INVENTORY.json","OBJECT_RESOURCES.json",
                        "actual-ledger.json","COMPACT_FILE_AUTHENTICATION.json",
                        "FULL_CLOSURE_METADATA_CHECK.json","RESOURCE_LINEAGE.json",
                        "RESTORE_CHECK.json","ARCHIVES.json","OUTER_ARCHIVE_INDEX.json")},
        "full_closure_inner_opened":False,"full_closure_inner_bytes_rehashed":False,
        "ref_mutated":False,"compiler_invoked":False,"replay_invoked":False,
        "cache_installed":False,"live_ledger_modified":False}
    (ROOT/"RETENTION_RESULT.json").write_bytes(encoded(result))
    print(json.dumps(result,sort_keys=True),flush=True)
    return result

def main():
    retain("BINDING.json",BIND_RAW)
    retain("retention_only.py",pathlib.Path(__file__).read_bytes())
    retain("AUTHORING_INPUTS.json",git_read(B["authoring_packet"]))
    retain("EXTERNAL_RAW_ONLY_AUDIT.json",git_read(B["external_raw_only_audit"]))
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
    prior_objects=original_json(B["prior_foundation"]["object_inventory"],"prior/OBJECT_INVENTORY.json")
    prior_costs=original_json(B["prior_foundation"]["object_resources"],"prior/OBJECT_RESOURCES.json")
    prior_auth=original_json(B["prior_foundation"]["authentication"],"prior/AUTHENTICATION.json")
    old_ledger_raw=git_read(B["prior_foundation"]["ledger"])
    retain("prior/actual-ledger.json",old_ledger_raw)
    need(prior_auth["status"]=="PASS_AUTHENTICATED_CANONICAL_ARTIFACTS_OBJECTS_AND_LEDGER",
         "prior143 original authentication status differs")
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
        bound,prebuild,resource=authenticate_receipts(raws,cfg,prior_objects,prior_costs)
        identity,cache,toolchain=inspect_closure_metadata(
            index,inventories["closure"],cfg,raws,bound,prebuild)
        objects,seen,ledger=inspect_compact(
            paths["accepted"],index,inventories["accepted"],raws,old_ledger_raw,toolchain)
        summary=finish_inspection(cfg,raws,bound,prebuild,resource,prior_objects,prior_costs,
                                  identity,cache,objects,seen,ledger)
        print(json.dumps({"status":summary["status"],"counts":summary["counts"]},sort_keys=True),flush=True)
    except Exception as error:
        inspection_error=type(error).__name__+": "+str(error)
        retain("INSPECTION_ERROR.json",encoded({
            "status":"ORIGINAL_ZIPS_AUTHENTICATED_DETAIL_INSPECTION_FAILED",
            "error":inspection_error,"original_bytes_preserved":True,
            "compact_acceptance_claimed":False,"full_closure_inner_opened":False}))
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
            "full_closure_inner_opened":False}))
        raise
