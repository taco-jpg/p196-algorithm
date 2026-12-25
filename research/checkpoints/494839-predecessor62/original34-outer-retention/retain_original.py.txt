#!/usr/bin/env python3
"""Retain the original34 setup failure; never open its inner tar archive."""
import base64, hashlib, json, math, os, pathlib, stat
import subprocess, sys, urllib.error, urllib.parse, urllib.request, zipfile

ROOT = pathlib.Path(os.environ["RUNNER_TEMP"]) / "w20-post14-34-retention-51754871754"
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
        if path=="/git/trees" and method=="POST":
            body=error.read(131072).decode("utf-8",errors="replace")
            detail={"method":method,"repository_path":path,"http_status":error.code,"response_body":body}
            (ROOT/"TREE_PUBLICATION_ERROR.json").write_bytes(encoded(detail))
            print("TREE_PUBLICATION_ERROR "+json.dumps(detail,sort_keys=True),flush=True)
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
    need(metadata["id"]==row["id"] and metadata["name"]==row["artifact_name"]
         and metadata["size_in_bytes"]==row["bytes"]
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
    """Authenticate outer source/receipt metadata; never open the inner tar."""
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
             and len(cfg["preservation_import_closure_sha256"])==191,"source closure differs")
        need(set(inventory)==set(identity["preserved_files"])|{"artifact-source.json","lake.tar.zst"},
             "outer member set differs")
        for name,p in identity["preserved_files"].items():
            need(inventory[name]==p,"outer member hash differs: "+name)
        need(inventory["lake.tar.zst"]=={"bytes":identity["archive_bytes"],
             "sha256":identity["archive_sha256"]},"opaque inner archive differs")
        for module,fingerprint in cfg["preservation_import_closure_sha256"].items():
            need(inventory["sources/lean/"+module.replace(".","/")+".lean"]["sha256"]==fingerprint,
                 "original source bytes differ")
        need(pin(read("evidence/INPUTS.json"))=={k:B["inputs"][k] for k in ("bytes","sha256","git_blob")},
             "original INPUTS bytes differ")
        cache=json.loads(read("cache-files.json"))
        need(cache["status"]=="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
             and cache["ledger"]==".lake/kernel-replay-ok.json"
             and len(cache["files"])==1100,"original cache manifest differs")
        union={}
        for name,key in (("COMPOSED_LEDGER.json","ledger"),("OBJECT_INVENTORY.json","objects"),
                         ("OBJECT_RESOURCES.json","resources"),("OUTPUT_FILES.json","outputs")):
            p=B["union_files"][name]
            need(cfg["foundation157"]["union_files"][name]==p,"immutable union pin differs")
            raw=read("evidence/gate-support/"+p["path"])
            need(pin(raw)=={k:p[k] for k in ("bytes","sha256","git_blob")},
                 "authenticated union bytes differ: "+name)
            union[key]=json.loads(raw);union[key+"_raw"]=raw
        def receipt(name):
            return json.loads(read("evidence/"+name))
        def receipt_pin(name):
            return FILES["raw/partial/evidence/"+name+".bin"]
        bound=receipt("w20-downstream-cache-binding.json")
        prebuild=receipt("w20-prebuild-verification.json")
        resource=receipt("w20-resource-monitor.json")
        intake=receipt("w20-foundation157-intake.json")
        source_binding=receipt("w20-downstream-input-binding.json")
        selected={p[5:-5].replace("/",".") for p in cfg["source_files"]}
        foundation=set(cfg["expected_existing157_sha256"])
        need(len(selected)==34 and len(foundation)==157 and not foundation&selected
             and len(union["ledger"])==6605 and len(union["outputs"])==1099
             and set(union["objects"])==set(union["resources"])==foundation,
             "original34/157/6605 scope differs")
        need(set(cache["modules"])==foundation|selected,"declared module scope differs")
        expected_outputs={}
        for module in sorted(foundation):
            stem=module.replace(".","/")
            names={".lake/build/lib/lean/"+stem+s
                   for s in (".olean",".olean.hash",".ilean",".ilean.hash",".trace")}
            names|={".lake/build/ir/"+stem+s for s in (".c",".c.hash")}
            need(set(cache["modules"][module])==names and len(cache["modules"][module])==7,
                 "preserved seven-output membership differs")
            obj=union["objects"][module]
            need(obj["source_sha256"]==cfg["expected_existing157_sha256"][module]
                 and union["resources"][module]["actual_object_key"]==obj["actual_object_key"],
                 "original source/object/cost identity differs")
            for name in names:
                current,old=cache["files"].get(name),union["outputs"].get(name)
                need(current is not None and old is not None
                     and {k:current[k] for k in ("bytes","sha256")}==
                         {k:old[k] for k in ("bytes","sha256")},
                     "declared preserved output hash differs: "+name)
                expected_outputs[name]=current
        need(len(expected_outputs)==1099 and all(cache["modules"][m]==[] for m in selected)
             and set(cache["files"])==set(expected_outputs)|{cache["ledger"]},
             "unexpected selected output or inner-manifest membership")
        ledger_pin=B["union_files"]["COMPOSED_LEDGER.json"]
        need({k:cache["files"][cache["ledger"]][k] for k in ("bytes","sha256")}==
                 {k:ledger_pin[k] for k in ("bytes","sha256")},"declared composed ledger differs")
        preledger_raw=read("evidence/w20-foundation157-prebuild-ledger.json")
        need(preledger_raw==union["ledger_raw"] and selected.isdisjoint(union["ledger"]),
             "original prebuild ledger differs")
        original_ledgers={}
        for label,p in B["original_actual_ledgers"].items():
            name="w20-foundation157-"+label+"-original-ledger.json"
            if label=="original143":
                name="w20-foundation157-original143-ledger.json"
            raw=read("evidence/"+name)
            need(pin(raw)=={k:p[k] for k in ("bytes","sha256","git_blob")},
                 "original actual ledger bytes differ: "+label)
            original_ledgers[label]=dict(pin(raw),entries=len(json.loads(raw)))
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
        need(bound["authenticated_foundation_objects"]==intake["objects"]==union["objects"]
             and bound["prior_object_resources"]==intake["prior_object_resources"]==
                 prebuild["prior_foundation_object_resources"]==
                 resource["prior_foundation_object_resources"]==union["resources"]
             and bound["foundation_output_files"]==intake["foundation_output_files"]==union["outputs"],
             "all157 original identities/output metadata/cost histories differ")
        need(bound["foundation_intake_sha256"]==prebuild["intake_sha256"]==
                 resource["foundation_intake_sha256"]==
                 inventory["evidence/w20-foundation157-intake.json"]["sha256"]
             and intake["status"]=="accepted14-and-authenticated-foundation157-restored"
             and intake["installed_output_count"]==1099 and intake["full_closure_source_count"]==157
             and intake["full_closure_file_count"]==1100
             and intake["full_closure_ledger_written"] is True
             and intake["ledger_composed_from_exact_authenticated_original_entries"] is True
             and intake["ledger_entries_synthesized"] is False
             and intake["original143_outputs_unchanged"] is True
             and intake["original143_resources_unchanged"] is True
             and intake["first_six_selected_outputs_unchanged_during_eight_adoption"] is True
             and intake["native_invocations"]==0 and intake["compiler_or_checker_executed"] is False,
             "actual157 adoption receipt differs")
        need(bound["prebuild_ledger_sha256"]==prebuild["ledger_before_sha256"]==
                 intake["composed_actual_ledger_sha256"]==ledger_pin["sha256"]
             and bound["prebuild_ledger_entries"]==intake["composed_actual_ledger_entries"]==6605,
             "composed original6605 ledger receipt binding differs")
        accepted=bound["accepted_prior_module_keys"]
        need(len(accepted)==120 and all(union["ledger"].get(m)==k for m,k in accepted.items())
             and len(bound["receipt_authenticated_unselected_keys"])==7
             and all(m not in union["ledger"] for m in bound["receipt_authenticated_unselected_keys"]),
             "120 authenticated selected keys or seven actual absences differ")
        need(prebuild["status"]=="DRIVER_FAILED" and prebuild["phase"]=="failed"
             and prebuild["canonical_started"] is False and prebuild["canonical_returncode"] is None
             and prebuild["prebuild_ledger_modified"] is False
             and prebuild["replay_keys_written_by_driver"] is False and prebuild["rows"]==[]
             and prebuild["errors"]==[{"type":"FileNotFoundError",
                  "message":"[Errno 2] No such file or directory: 'lake'"}],
             "actual pre-spawn launcher failure differs")
        active=prebuild["active_target"];capture=active["capture"]
        need(active["module"]==B["first_planned_target"]
             and active["status"]=="running" and capture["status"]=="starting"
             and capture["command"]==["lake","build",B["first_planned_target"]]
             and capture["returncode"] is None and capture["full_capture"] is False
             and "pid" not in capture,"interrupted pre-spawn record differs")
        streams={}
        for stream in ("stdout","stderr"):
            name="evidence/w20-prebuild-logs/"+B["first_planned_target"]+"."+stream+".log"
            actual=inventory[name]
            need(actual=={"bytes":0,"sha256":hashlib.sha256(b"").hexdigest()}
                 and actual=={k:capture[stream][k] for k in ("bytes","sha256")},
                 "pre-spawn empty stream differs")
            streams[stream]=FILES["raw/partial/"+name+".bin"]
        need("canonical_capture" not in prebuild
             and "evidence/w20-downstream-verification.json" not in inventory,
             "unexpected canonical invocation or receipt")
        need(resource["status"]=="failed" and resource["driver_returncode"]==
                 resource["canonical_returncode"]==1
             and resource["actual_canonical_returncode"] is None
             and resource["canonical_was_started"] is False
             and resource["replay_ledger_modified_by_monitor"] is False
             and resource["invocation_limit_seconds"]==resource["module_limit_seconds"]==1200
             and resource["memory_limit_bytes"]==6442450944 and resource["violations"]==[]
             and resource["invocations"]==[] and resource["module_totals_seconds"]=={},
             "original zero-native/resource/canonical boundary differs")
        old_totals={m:r["known_same_object_compile_replay_seconds"] for m,r in union["resources"].items()}
        need(resource["known_prior_plus_current_module_seconds"]==old_totals
             and resource["prior_same_object_compile_replay_seconds"]==old_totals
             and resource["prior_unreplayed_object_resources"]=={}
             and prebuild["prior_unreplayed_object_resources"]=={},
             "original157 resource histories changed")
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
        value=receipt("w20-prebuild-fixtures.json")
        execution=receipt("w20-prebuild-fixtures-execution.json")
        need(value["schema"]=="p196-post14-34-prebuild-python-fixtures-v1"
             and value["status"]=="passed" and value["tests_run"]==17
             and value["failures"]==value["errors"]==0
             and value["memory_limit_bytes"]==2147483648
             and value["lean_or_checker_invoked"] is False
             and value["real_cache_installed_or_mutated"] is False
             and value["canonical_subprocesses_mocked"] is True,"original17 fixture differs")
        for name in ("prebuild_verify.py","prebuild_monitor.py","test_prebuild_verify.py"):
            expected=cfg["support_files"]["gate/"+name]
            need(all(value["source_files"][name][k]==expected[k] for k in ("bytes","sha256")),
                 "actual17 fixture source differs")
        need(execution["schema"]=="p196-post14-34-prebuild-fixture-execution-v1"
             and execution["status"]=="passed" and execution["returncode"]==0
             and execution["timed_out"] is False and execution["source_commit"]==B["source_commit"]
             and execution["inputs_sha256"]==B["inputs"]["sha256"]
             and execution["test_source_sha256"]==
                 cfg["support_files"]["gate/test_prebuild_verify.py"]["sha256"]
             and execution["receipt_sha256"]==inventory["evidence/w20-prebuild-fixtures.json"]["sha256"]
             and execution["log_sha256"]==inventory["evidence/w20-prebuild-fixtures.log"]["sha256"]
             and execution["process_virtual_memory_limit_bytes"]==2147483648
             and execution["command_wall_limit_seconds"]==120,"original17 execution differs")
        fixtures["w20-prebuild-fixtures"]=dict(receipt_pin("w20-prebuild-fixtures.json"),tests_run=17)
        summary={"schema":"p196-post14-34-outer-receipt-retention-v1",
            "status":"ORIGINAL_SETUP_FAILURE_OUTER_RECEIPTS_AUTHENTICATED_NOT_ACCEPTANCE",
            "source_commit":B["source_commit"],"original_run_id":B["original_run_id"],
            "original_job_id":B["original_job_id"],"original_run_conclusion":"failure",
            "raw_prebuild_status":prebuild["status"],"canonical_started":False,
            "actual_native_compile_count":0,"actual_native_replay_count":0,
            "new_successful_objects":[],"new_selected_ledger_keys":[],
            "selected_module_count":34,"selected_lean_invocations":0,
            "first_launcher_spawn_failed":B["first_planned_target"],
            "interrupted_active_target":active,"completed_driver_rows":[],
            "preserved_foundation_count":157,"declared_preserved_output_count":1099,
            "all157_declared_output_hashes_match_authenticated_union":True,
            "all157_original_resource_histories_unchanged":True,
            "original_actual_ledgers":original_ledgers,
            "explicit_composed_prebuild_ledger":dict(pin(preledger_raw),entries=6605),
            "declared_inner_ledger_matches_composed_pin":True,
            "actual_hosted_fixture_count":64,"actual_fixture_records":fixtures,
            "actual_parser_record":receipt_pin("w20-post14-34-parser.json"),
            "raw_cache_binding":receipt_pin("w20-downstream-cache-binding.json"),
            "raw_foundation157_intake":receipt_pin("w20-foundation157-intake.json"),
            "raw_prebuild":receipt_pin("w20-prebuild-verification.json"),
            "raw_resource":receipt_pin("w20-resource-monitor.json"),
            "empty_spawn_streams":streams,"resource_violations":[],
            "inner_archive_opened":False,"inner_member_bytes_rehashed":False,
            "current_inner_ledger_bytes_read":False,"current_object_keys_recomputed":False,
            "inspection_scope":"Original ZIPs and outer records only; prior157 binary authentication is inherited.",
            "compiler_invoked_by_retention":False,"kernel_replay_invoked_by_retention":False,
            "cache_installed":False,"ledger_modified_by_retention":False,"acceptance_inferred":False}
        retain("PRESERVED_OUTPUT_METADATA.json",encoded(expected_outputs))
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
        "acceptance_inferred":False,"inner_archive_opened":False,
        "inner_member_bytes_rehashed":False,"current_object_keys_recomputed":False,
        "inspection_scope":B["retention_scope"]}
    retain("RETENTION.json",encoded(root_record))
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
    commit=api("/git/commits","POST",{"message":"[skip ci] Retain original setup-only cohort34 artifacts 51754871754",
        "tree":tree,"parents":[B["source_commit"]]})["sha"]
    readback=api("/git/commits/"+commit)
    need(readback["tree"]["sha"]==tree and [p["sha"] for p in readback["parents"]]==[B["source_commit"]],
         "unreferenced retention commit readback differs")
    result={"status":"UNREFERENCED_ORIGINAL_RETENTION_COMMIT_CREATED",
        "commit":commit,"tree":tree,"parent":B["source_commit"],"root":B["retention_root"],
        "retention_pin":FILES["RETENTION.json"],"file_count":len(FILES),
        "key_receipts":{name:p for name,p in FILES.items()
            if name in ("DIAGNOSTIC_SUMMARY.json","RESTORE_CHECK.json","ARCHIVES.json",
                        "OUTER_ARCHIVE_INDEX.json","PRESERVED_OUTPUT_METADATA.json")
            or name.startswith("raw/partial/evidence/w20-prebuild-logs/")
            or name in ("raw/partial/evidence/w20-resource-monitor.json.bin",
                        "raw/partial/evidence/w20-prebuild-verification.json.bin")},
        "ref_mutated":False,"compiler_invoked":False,"replay_invoked":False,
        "cache_installed":False,"ledger_modified":False,"acceptance_inferred":False,
        "inner_archive_opened":False,"inner_member_bytes_rehashed":False,
        "current_object_keys_recomputed":False}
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
    need(set(steps)=={int(n) for n in B["original_step_outcomes"]}
         and all(steps[int(n)]["conclusion"]==status for n,status in B["original_step_outcomes"].items()),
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
    outer_index={}
    for role,path in paths.items():
        records={}
        with zipfile.ZipFile(path) as archive:
            for name,expected in sorted(inventories[role].items()):
                if name=="lake.tar.zst":
                    records[name]=dict(expected,retention_path=None,inner_archive_opened=False)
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
