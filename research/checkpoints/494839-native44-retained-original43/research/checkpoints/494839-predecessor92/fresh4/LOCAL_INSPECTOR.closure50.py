#!/usr/bin/env python3
"""Inspect the sole original Fresh4 partial ZIP using exact pinned local metadata.

This adapter has no acquisition, network, publication, ref, compiler, replay or
live cache/ledger path. Three completed objects and one complete failure are
bound to original raw receipts. Fifty accepted .olean copies are diagnostic-only
and separately indexed within the same stream; old keys are never recomputed.
"""
import argparse, hashlib, json, math, os, pathlib, resource, shutil, stat
import subprocess, sys, signal, tarfile, time, zipfile

WORKSPACE = pathlib.Path("/workspace/scratch/494839441414")
INPUT_DIRECTORY = WORKSPACE / "runtime_fresh4_51834259328_custody/partial_input"
OUTPUT_DIRECTORY = pathlib.Path("/dev/shm/p196_fresh4_51834259328_partial_inspection")
PRIOR_DIRECTORY = WORKSPACE / "runtime_next26_recovery/actual191_custody"
EVIDENCE_PATH = INPUT_DIRECTORY.parent / "EVIDENCE_AUTHENTICATION.json"
PLAN_PIN = {"git_blob":"c2699dadc630dedeb09417d8833071a405dd04d9","bytes":5240,"sha256":"a263cc8ae25cd2e1f8d5aa050329c6d3418c80e3cca66bc6999acb87fea18253"}
BINDING_PIN = {"git_blob":"b005672db9d033d0450d783929f5ba5f1f7f0744","bytes":42779,"sha256":"94b7cc15c959222c14eba5aabdb648ae90f059f3a249ee500638da2436c5b273"}
INSPECTOR_PIN = {"git_blob":"c0ecf81bcc35250fd670e5df7e3d763f1f5a5bf5","bytes":70328,"sha256":"c374357e0f8213f46fc83fa204ab920f1d0159aba9597424890b94f372ef0c61"}
EVIDENCE_PIN = {"git_blob":"785d64c225d3d1d988ba36eb776614d19525a79e","bytes":13855,"sha256":"c631b178ad60b5986e862afc3183eb03fa2f5579e725bf93e5a0dea69758b47c"}
LOCAL_ADAPTER_PREDECESSOR_PIN = {"git_blob":"7ec86c2f65932be5c1528e1587c83db7d189568b","bytes":61315,"sha256":"b47fa4a189f0b73123700275e9215f814a182726bc32d237a9eae08a32ca1ddd"}
ORIGINAL_BINDING_PIN = {"git_blob":"3e7ec8f6d9da66ffd583dd74a02531f5fb1ef81a","bytes":23756,"sha256":"cbf231106eb448c2a74e273bb71e2c2e0542f97fa8c14ff706fb5262c780e2d3"}
ROOT = None
OUT = None
B = None
BIND_RAW = None
LOCAL_PLAN = None
LOCAL_BYTES = {}
LOCAL_READS = {}
FILES = {}
INNER_PASS = {"started":False,"completed":False,"member_headers_read":0,
    "new_output_files_read":0,"actual_ledger_bytes_read":False,
    "new_object_keys_computed":0,"prior_output_files_rehashed":0,
    "diagnostic_accepted_olean_files_read":0}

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

def read_selected_inner(archive,cache,selected_outputs):
    """One stream: selected21 outputs, ledger, and 50 separately indexed diagnostic .oleans."""
    need(not INNER_PASS["started"],"Refuse a second inner archive pass")
    expected=cache["files"]
    need(len(selected_outputs)==B["new_output_count"]==21 and cache["ledger"] not in selected_outputs
         and all(name in expected for name in selected_outputs),"selected inner scope differs")
    diagnostics=B["optional_diagnostic_olean_copies"]["files"]
    need(len(diagnostics)==50 and not set(diagnostics)&set(selected_outputs)
         and cache["ledger"] not in diagnostics and set(diagnostics)<=set(expected)
         and sum(row["bytes"] for row in diagnostics.values())==21913168
         and sum(row["bytes"] for row in diagnostics.values())<=32*(1<<20),
         "separate diagnostic .olean scope differs")
    for name,declared in diagnostics.items():
        need(name.endswith(".olean")
             and {k:expected[name][k] for k in ("bytes","sha256")}==
                 {k:declared[k] for k in ("bytes","sha256")},
             "diagnostic byte pin differs from accepted191 metadata")
    need(sum(row["bytes"] for row in expected.values())<=512*(1<<20),
         "declared inner expansion exceeds bound")
    packed=ROOT/"original-partial-lake.tar.zst"
    with archive.open("lake.tar.zst") as source, packed.open("xb") as target:
        for block in iter(lambda:source.read(1<<20),b""):
            target.write(block)
    process=subprocess.Popen(["timeout","--kill-after=5s","180s","zstd","-q","-d","-c",str(packed)],
        stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
    INNER_PASS["started"]=True
    seen={};payload={};diagnostic_copies={};ledger_raw=None;expanded=0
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
                diagnostic=member.name in diagnostics
                row={"bytes":member.size,"mode":member.mode,"archive_type":"regular",
                     "declared_sha256":declared["sha256"],"bytes_hashed":selected or is_ledger or diagnostic,
                     "diagnostic_accepted_olean_only":diagnostic}
                if selected or is_ledger or diagnostic:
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
                    elif is_ledger:
                        ledger_raw=raw;INNER_PASS["actual_ledger_bytes_read"]=True
                        retain("actual-ledger.json",raw)
                    else:
                        destination="diagnostic-accepted-olean-bytes/"+member.name+".bin"
                        diagnostic_copies["lean/"+member.name]=dict(
                            retain(destination,raw),retention_path=destination,
                            module=diagnostics[member.name]["module"],
                            source_sha256=diagnostics[member.name]["source_sha256"],
                            diagnostic_only=True,object_key_recomputed=False)
                        INNER_PASS["prior_output_files_rehashed"]+=1
                        INNER_PASS["diagnostic_accepted_olean_files_read"]+=1
                seen[member.name]=row
                INNER_PASS["member_headers_read"]=len(seen)
        tail=0
        for block in iter(lambda:process.stdout.read(1<<20),b""):
            tail+=len(block)
            need(tail<=1<<20 and not block.strip(b"\0"),"unexpected trailing archive data")
        error=process.stderr.read(65536)
        need(process.wait(timeout=10)==0,"bounded zstd process failed")
        need(set(seen)==set(expected) and len(payload)==B["new_output_count"]==21 and ledger_raw is not None,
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
    need(set(diagnostic_copies)=={"lean/"+name for name in diagnostics}
         and INNER_PASS["prior_output_files_rehashed"]==
             INNER_PASS["diagnostic_accepted_olean_files_read"]==50,
         "diagnostic .olean copies are incomplete")
    retain("DIAGNOSTIC_ACCEPTED_OLEAN_FILES.json",encoded(diagnostic_copies))
    INNER_PASS["completed"]=True
    return payload,ledger_raw,seen

def inspect_partial(path,inventory,cfg):
    """Preserve accepted191; authenticate three completed objects and separate diagnostic copies."""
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
             and 1338+B["new_output_count"]<=len(cache["files"])<=1345+B["new_output_count"],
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
        need(len(selected)==B["selected_modules"]==cfg["counts"]["selected"]["modules"]==4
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
             and len(completed)==3 and completed<=selected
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
        need(prebuild["schema"]==B["receipt_contract"]["prebuild_schema"]
             and resource["scope_schema"]==B["receipt_contract"]["monitor_schema"]
             and prebuild["status"]==B["expected_prebuild_status"]=="PREBUILD_FAILED_CANONICAL_NOT_RUN"
             and prebuild["phase"]=="complete" and prebuild["errors"]==B["expected_prebuild_errors"]==[]
             and prebuild["active_target"] is None
             and prebuild["canonical_started"] is False and prebuild["canonical_returncode"] is None
             and prebuild["prebuild_ledger_modified"] is False
             and prebuild["replay_keys_written_by_driver"] is False
             and prebuild["prebuild_target_count"]==B["expected_prebuild_targets"]==len(selected)
             and prebuild["preserved_foundation_count"]==191
             and prebuild["preserved_unreplayed_count"]==0
             and prebuild["preserved_unreplayed_modules"]==[]
             and prebuild["prior_unreplayed_object_resources"]=={}
             and prebuild["all_selected_modules_fresh"] is True,
             "original complete prebuild failure receipt differs")
        rows=prebuild["rows"]
        failed=set(B["expected_failed_modules"])
        need(len(failed)==1 and not failed&completed and failed<=selected
             and B["expected_blocked_modules"]==[],
             "exact completed failure scope differs")
        completed_rows=[row for row in rows if row["module"] in completed]
        failed_rows=[row for row in rows if row["module"] in failed]
        need(len(rows)==4 and len({row["module"] for row in rows})==4
             and {row["module"] for row in rows}==completed|failed==selected
             and [row["module"] for row in completed_rows]==B["completed_unreplayed_modules"]
             and [row["module"] for row in failed_rows]==B["expected_failed_modules"]
             and prebuild["module_states"]==
                 {**{m:"built-unreplayed" for m in completed},**{m:"prebuild-failed" for m in failed}},
             "complete original driver rows differ")
        failure_row=failed_rows[0];failed_module=failure_row["module"]
        active=prebuild["active_target"];capture=failure_row["capture"]
        need(active is None and failure_row["status"]=="prebuild-failed"
             and failure_row["returncode"]==capture["returncode"]==1
             and failure_row["command"]==capture["command"]==["lake","build",failed_module]
             and capture["status"]=="returned" and capture["full_capture"] is True
             and isinstance(capture["pid"],int) and capture["pid"]>0,
             "completed failed compiler capture differs")
        uninvoked=selected-completed-failed
        need(uninvoked==set(B["expected_blocked_modules"])
             and all(cache["modules"][m]==[] for m in uninvoked),
             "uninvoked or blocked target scope differs")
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
        failed_files=set(cache["modules"][failed_module])
        need(failed_files<=module_names(failed_module),"failed target has undeclared outputs")
        failed_outputs={name:cache["files"][name] for name in sorted(failed_files)}
        need(len(selected_outputs)==B["new_output_count"]
             and not set(selected_outputs)&set(expected_outputs)
             and not failed_files&(set(selected_outputs)|set(expected_outputs))
             and set(cache["files"])==set(expected_outputs)|set(selected_outputs)|failed_files|{cache["ledger"]},
             "undeclared or overlapping inner output scope")
        need({k:cache["files"][cache["ledger"]][k] for k in ("bytes","sha256")}==
             {k:ledger_pin[k] for k in ("bytes","sha256")},"declared saved ledger differs")
        preledger_raw=read("evidence/w20-foundation191-prebuild-ledger.json")
        need(preledger_raw==prior_ledger_raw and selected.isdisjoint(prior_ledger),
             "original prebuild ledger differs")
        streams={}
        for row in completed_rows:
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
        streams[failed_module]={}
        for stream in ("stdout","stderr"):
            name="evidence/w20-prebuild-logs/"+failed_module+"."+stream+".log"
            need(name in inventory
                 and inventory[name]=={k:capture[stream][k] for k in ("bytes","sha256")},
                 "complete failed compiler stream bytes differ")
            streams[failed_module][stream]=FILES["raw/partial/"+name+".bin"]
        need("canonical_capture" not in prebuild
             and "evidence/w20-downstream-verification.json" not in inventory,
             "unexpected canonical invocation or receipt")
        toolchain_raw=read("evidence/lean-toolchain")
        need(pin(toolchain_raw)==B["toolchain"]
             and toolchain_raw==b"leanprover/lean4:v4.19.0\n","actual toolchain bytes differ")
        need(resource["status"]=="failed"
             and resource["driver_returncode"]==resource["canonical_returncode"]
             and resource["driver_returncode"]==1
             and resource["actual_canonical_returncode"] is None
             and resource["canonical_was_started"] is False
             and resource["replay_ledger_modified_by_monitor"] is False
             and resource["invocation_limit_seconds"]==resource["module_limit_seconds"]==1200
             and resource["memory_limit_bytes"]==6442450944
             and resource["driver_status"]==prebuild["status"],
             "actual failed resource/canonical boundary differs")
        invocations=resource["invocations"]
        need(len(invocations)==B["expected_native_compile_count"]==len(completed)+1
             and all(row["kind"]=="compile" for row in invocations)
             and len({row["module"] for row in invocations})==len(invocations)
             and {row["module"] for row in invocations}==completed|failed,
             "actual native compiler invocation scope differs")
        by_module={row["module"]:row for row in invocations}
        totals=resource["module_totals_seconds"]
        need(set(totals)==completed|failed and resource["auxiliary_totals_seconds"]=={},
             "actual compile-only module cost scope differs")
        for module,row in by_module.items():
            seconds=totals[module]
            need(isinstance(seconds,(int,float)) and not isinstance(seconds,bool)
                 and math.isfinite(seconds) and seconds>0
                 and seconds==row["elapsed_seconds"]
                 and row["target_key"]==module and row["samples"]>0
                 and row["end_boot_seconds"] is not None,
                 "actual invocation/cumulative cost differs")
            need(seconds<1200 and row["max_sampled_virtual_bytes"]<=6442450944
                 and row["max_observed_kernel_vm_peak_bytes"]<=6442450944,
                 "original invocation exceeded its recorded bound")
        need(resource["violations"]==B["expected_resource_violations"]==[],
             "current completed failure resource violations differ")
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
        diagnostic_modules={row["module"]
            for row in B["optional_diagnostic_olean_copies"]["files"].values()}
        need(len(diagnostic_modules)==50
             and diagnostic_modules==set(cfg["required_import_closure_sha256"])-selected
             and diagnostic_modules<=foundation
             and B["optional_diagnostic_olean_copies"]["exact_current_required54_minus_selected4"] is True,
             "diagnostic accepted import closure differs from the exact original54-minus4")
        for name,declared in B["optional_diagnostic_olean_copies"]["files"].items():
            module=declared["module"]
            need(module in foundation and name in prior_outputs
                 and declared["source_sha256"]==cfg["expected_existing191_sha256"][module]
                 and {k:declared[k] for k in ("bytes","sha256")}==
                     {k:prior_outputs[name][k] for k in ("bytes","sha256")},
                 "diagnostic copy is not the original accepted191 byte identity")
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
        failure_history={
            "schema":"p196-original-completed-compiler-failure-history-v1",
            "status":"COMPLETED_COMPILER_FAILED_NOT_ACCEPTED",
            "module":failed_module,
            "source":cfg["source_files"]["lean/"+failed_module.replace(".","/")+".lean"],
            "source_commit":B["source_commit"],"run_id":B["original_run_id"],
            "job_id":B["original_job_id"],"raw_resource":receipt_pin("w20-resource-monitor.json"),
            "raw_prebuild":receipt_pin("w20-prebuild-verification.json"),
            "raw_prebuild_status":prebuild["status"],"raw_prebuild_errors":prebuild["errors"],
            "raw_active_target":active,"original_failed_driver_row":failure_row,
            "observed_compile_seconds":totals[failed_module],
            "original_invocation":by_module[failed_module],"resource_violations":resource["violations"],
            "actual_outer_streams":streams[failed_module],"stream_completeness_claimed":True,
            "failed_module_declared_output_files":failed_outputs,
            "failed_payload_bytes_read":False,"failed_module_object_adopted":False,
            "canonical_started":False,"ledger_modified":False,
            "budget_reset":False,"acceptance_inferred":False}
        earlier=B["earlier_selected_source_failure"]
        high="P196.W20ScalarT240.Terminal16HighTailCut"
        need(earlier["old_cost_applied_to_new_source"] is False
             and B["earlier_failed_source_cost_applied_to_changed_current_object"] is False
             and earlier["completed_objects"]==0 and earlier["compile_seconds"]==1200.150590535
             and earlier["failed_source"]["git_blob"]=="39bbf01c3e2d2581e49b4bdfd7509d2b4492b908"
             and new_objects[high]["source_git_blob"]=="50c51e2c9258d931df330a513ffc49e1d340f317"
             and new_resources[high]["compile_replay_seconds"]==totals[high],
             "earlier changed-source timeout was conflated with the new object")
        retain("EARLIER_SELECTED_SOURCE_FAILURE.json",encoded(earlier))
        failures={failed_module:failure_history}
        history={"schema":"p196-terminal16-leaf4-original-failure-lineage-v1",
            "accepted191_resource_lineage":FILES["prior191/records/RESOURCE_LINEAGE.json"],
            "accepted191_resource_lineage_preserved_exactly":True,
            "current_source_commit":B["source_commit"],"current_run_id":B["original_run_id"],
            "current_failures":failures,"earlier_selected_source_failure":earlier,
            "earlier_selected_source_failure_record":FILES["EARLIER_SELECTED_SOURCE_FAILURE.json"],
            "earlier_failed_source_cost_applied_to_changed_current_object":False,
            "failed_costs_applied_to_successful_objects":False,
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
        summary={"schema":"p196-terminal16-leaf4-partial-only-original-authentication-v1",
            "status":"ORIGINAL_THREE_UNREPLAYED_OBJECTS_AUTHENTICATED_NOT_ACCEPTANCE",
            "source_commit":B["source_commit"],"original_run_id":B["original_run_id"],
            "original_job_id":B["original_job_id"],"original_run_conclusion":"failure",
            "raw_prebuild_status":prebuild["status"],"raw_prebuild_errors":prebuild["errors"],
            "canonical_started":False,"actual_native_compile_count":len(invocations),"actual_native_replay_count":0,
            "new_successful_objects":sorted(completed),"new_selected_ledger_keys":[],
            "selected_module_count":len(selected),"blocked_or_uninvoked_modules":sorted(uninvoked),
            "current_failed_modules":sorted(failed),"current_failure_kind":"completed-returncode-1",
            "current_active_target":active,"current_module_compile_seconds":totals,
            "completed_driver_rows":completed_rows,"failed_driver_rows":failed_rows,
            "earlier_selected_source_failure":earlier,
            "earlier_failed_source_cost_applied_to_changed_current_object":False,
            "preserved_foundation_count":191,"preserved_unreplayed_count":0,
            "authenticated_object_count_after_intake":len(all_objects),"unreplayed_object_count":len(new_objects),
            "prior_declared_output_count":1337,"new_authenticated_output_count":len(new_outputs),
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
            "diagnostic_accepted_olean_files":FILES["DIAGNOSTIC_ACCEPTED_OLEAN_FILES.json"],
            "diagnostic_accepted_olean_count":50,"diagnostic_accepted_olean_bytes":21913168,
            "diagnostic_copies_in_new_object_or_output_union":False,
            "old_object_keys_recomputed":0,
            "inner_pass":dict(INNER_PASS),"actual_inner_header_count":len(headers),
            "object_key_api":B["object_key_api"],"toolchain":B["toolchain"],
            "inspection_scope":"One current partial ZIP only. Read 21 successful payloads and the saved ledger in one bounded inner pass; separately copy the exact50 accepted repository-module .olean import closure for diagnostics. Other prior outputs and failed output payloads are skipped. No old keys are recomputed and no diagnostic file enters the new-object/output union.",
            "evidence_artifact_acquired_by_this_workflow":False,
            "evidence_artifact_opened_by_this_workflow":False,
            "compiler_invoked_by_retention":False,"kernel_replay_invoked_by_retention":False,
            "cache_installed":False,"ledger_modified_by_retention":False,
            "failed_source_budget_reset":False,"acceptance_inferred":False}
        retain("PRESERVED_OUTPUT_METADATA.json",encoded(expected_outputs))
        retain("DIAGNOSTIC_SUMMARY.json",encoded(summary))
        retain("AUTHENTICATION.json",encoded(summary))
        return summary

def open_local_regular(path, maximum):
    path = pathlib.Path(path)
    need(path.is_absolute() and str(path) == path.as_posix()
         and ".." not in path.parts and "\\" not in str(path)
         and "\x00" not in str(path), "Local input path is not absolute and canonical")
    need(path != pathlib.Path("/") and maximum >= 0, "Invalid local file bound")
    directory = os.open("/", os.O_RDONLY | os.O_DIRECTORY)
    try:
        for part in path.parts[1:-1]:
            following = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW,
                                dir_fd=directory)
            os.close(directory)
            directory = following
        fd = os.open(path.name, os.O_RDONLY | os.O_NOFOLLOW, dir_fd=directory)
    finally:
        os.close(directory)
    try:
        info = os.fstat(fd)
        need(stat.S_ISREG(info.st_mode) and info.st_size <= maximum,
             "Local input is nonregular or oversized")
        return fd, info
    except BaseException:
        os.close(fd)
        raise


def read_local_pin(path, expected):
    need(set(expected) == {"bytes", "sha256", "git_blob"}
         and isinstance(expected["bytes"], int) and not isinstance(expected["bytes"], bool)
         and 0 <= expected["bytes"] <= 128 * (1 << 20),
         "Local immutable pin shape differs")
    fd, before = open_local_regular(path, expected["bytes"])
    with os.fdopen(fd, "rb") as stream:
        raw = stream.read(expected["bytes"] + 1)
        after = os.fstat(stream.fileno())
    need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns)
         == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
         "Local immutable input changed while reading")
    need(pin(raw) == expected, "Local immutable bytes differ")
    return raw


def git_blob(expected):
    need(set(expected) == {"bytes", "sha256", "git_blob"},
         "Unexpected local immutable lookup")
    key = expected["git_blob"]
    need(key in LOCAL_PLAN["pinned_blobs"], "Immutable blob absent from the fixed local map")
    row = LOCAL_PLAN["pinned_blobs"][key]
    need({k: row[k] for k in ("bytes", "sha256", "git_blob")} == expected,
         "Requested immutable pin differs from local map")
    if key not in LOCAL_BYTES:
        raw = read_local_pin(row["local_path"], expected)
        LOCAL_BYTES[key] = raw
        LOCAL_READS[key] = {"pin": expected, "local_path": row["local_path"]}
    need(pin(LOCAL_BYTES[key]) == expected, "Cached local immutable bytes differ")
    return LOCAL_BYTES[key]


def setup(args):
    global B, BIND_RAW, LOCAL_PLAN, ROOT, OUT
    need(pathlib.Path(args.input_plan) == INPUT_DIRECTORY / "LOCAL_PIN_PLAN.json",
         "Input plan path differs from the owned fixed map")
    plan_raw = read_local_pin(args.input_plan, PLAN_PIN)
    LOCAL_PLAN = json.loads(plan_raw)
    need(LOCAL_PLAN["schema"] == "p196-local-pinned-partial-inspection-inputs-v1"
         and LOCAL_PLAN["binding"] == BINDING_PIN
         and LOCAL_PLAN["source"] == INSPECTOR_PIN
         and LOCAL_PLAN["local_adapter_predecessor"] == LOCAL_ADAPTER_PREDECESSOR_PIN
         and LOCAL_PLAN["evidence_authentication"] == EVIDENCE_PIN,
         "Local input plan identity differs")
    BIND_RAW = read_local_pin(INPUT_DIRECTORY / "BINDING.json", BINDING_PIN)
    B = json.loads(BIND_RAW)
    need(LOCAL_PLAN["diagnostic_closure"]==
         B["optional_diagnostic_olean_copies"]["closure_metadata"],
         "diagnostic closure provenance differs")
    baseline_raw = read_local_pin(INPUT_DIRECTORY / "reviewed_partial_retention.py", INSPECTOR_PIN)
    cfg_raw = read_local_pin(INPUT_DIRECTORY / "ORIGINAL_INPUTS.json",
                            {k: B["inputs"][k] for k in ("bytes", "sha256", "git_blob")})
    key_api_raw = read_local_pin(INPUT_DIRECTORY / "OBJECT_KEY_API.py", B["object_key_api"])
    toolchain_raw = read_local_pin(INPUT_DIRECTORY / "original-toolchain.txt", B["toolchain"])
    evidence_raw = read_local_pin(EVIDENCE_PATH, EVIDENCE_PIN)
    evidence = json.loads(evidence_raw)
    need(evidence["schema"] == "p196-original-evidence-outer-authentication-v1"
         and evidence["status"] == "ORIGINAL_EVIDENCE_OUTER_AUTHENTICATED"
         and evidence["artifact_id"] == B["excluded_evidence_artifact"]["artifact_id"]
         and evidence["artifact_sha256"] == B["excluded_evidence_artifact"]["sha256"]
         and evidence["original_run_id"] == B["original_run_id"]
         and evidence["original_job_id"] == B["original_job_id"]
         and evidence["source_commit"] == B["source_commit"]
         and evidence["original_artifact_acquisitions"] == 1
         and evidence["outer_passes"] == 1 and evidence["inner_passes"] == 0
         and evidence["acceptance_inferred"] is False
         and evidence["prebuild_status"] == "PREBUILD_FAILED_CANONICAL_NOT_RUN"
         and evidence["prebuild_phase"] == "complete" and evidence["prebuild_errors"] == []
         and evidence["active_target"] is None and evidence["resource_violations"] == []
         and len(evidence["completed_rows"]) == 3 and len(evidence["failed_rows"]) == 1
         and evidence["actual_failed_modules"] == B["expected_failed_modules"],
         "Completed external evidence custody differs")
    expected_rows = {}
    for name, row in B["foundation191"]["files"].items():
        expected = {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        expected_rows[expected["git_blob"]] = expected
        local = LOCAL_PLAN["pinned_blobs"].get(expected["git_blob"])
        need(local is not None and local["local_path"] == str(PRIOR_DIRECTORY / pathlib.PurePosixPath(name).name)
             and local["path"] == row["path"], "Prior191 local file mapping differs")
    need(set(LOCAL_PLAN["pinned_blobs"]) == set(expected_rows) and len(expected_rows) == 8,
         "The local map is not the exact eight original191 records")
    for expected in expected_rows.values():
        git_blob(expected)
    need(pathlib.Path(args.partial) == pathlib.Path(LOCAL_PLAN["partial_zip"]["path"])
         and pathlib.Path(args.partial).parent == INPUT_DIRECTORY
         and {k: LOCAL_PLAN["partial_zip"][k] for k in B["artifacts"][0]} == B["artifacts"][0],
         "Explicit local partial path or original artifact identity differs")
    need(pathlib.Path(args.output) == OUTPUT_DIRECTORY
         and LOCAL_PLAN["output_directory"] == str(OUTPUT_DIRECTORY)
         and OUTPUT_DIRECTORY.parent == pathlib.Path("/dev/shm")
         and OUTPUT_DIRECTORY.parent.resolve() == OUTPUT_DIRECTORY.parent
         and not OUTPUT_DIRECTORY.parent.is_symlink(),
         "Output must be the new confined shared-memory inspection directory")
    need(resource.getrlimit(resource.RLIMIT_AS) == (2147483648, 2147483648),
         "Require the inherited exact 2GiB address-space limit")
    need(shutil.which("zstd") == "/usr/bin/zstd"
         and shutil.which("timeout") == "/usr/bin/timeout",
         "Pinned local decompression utilities are unavailable")
    source_path = pathlib.Path(__file__).absolute()
    fd, source_info = open_local_regular(source_path, 128 * (1 << 20))
    with os.fdopen(fd, "rb") as stream:
        source_raw = stream.read(source_info.st_size + 1)
    need(len(args.script_sha256) == 64
         and hashlib.sha256(source_raw).hexdigest() == args.script_sha256,
         "Local adapter source digest differs from the reviewed command")
    need(INPUT_DIRECTORY.resolve() == INPUT_DIRECTORY
         and not INPUT_DIRECTORY.is_symlink(), "Owned output parent is not canonical")
    output_path = pathlib.Path(args.output)
    output_path.mkdir(mode=0o700, exist_ok=False)
    ROOT = output_path
    OUT = ROOT / "retained"
    OUT.mkdir(mode=0o700)
    retain("LOCAL_PIN_PLAN.json", plan_raw)
    retain("BINDING.json", BIND_RAW)
    retain("LOCAL_INSPECTOR.py", source_raw)
    retain("retention_inspector_baseline.py", baseline_raw)
    retain("raw/ORIGINAL_INPUTS.json", cfg_raw)
    retain("OBJECT_KEY_API.py", key_api_raw)
    retain("original-toolchain.txt", toolchain_raw)
    retain("CURRENT_EXTERNAL_EVIDENCE_CUSTODY.json", evidence_raw)
    return json.loads(cfg_raw), evidence


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--input-plan", required=True)
    parser.add_argument("--partial", required=True)
    parser.add_argument("--output", required=True)
    parser.add_argument("--script-sha256", required=True)
    args = parser.parse_args()
    began = time.monotonic()
    cfg, evidence = setup(args)
    need(B["schema"]=="p196-terminal16-leaf4-local-partial-original-binding-v1"
         and len(B["artifacts"])==1 and B["artifacts"][0]["name"]=="partial"
         and B["artifacts"][0]["id"]==17867887262
         and B["excluded_evidence_artifact"]["artifact_id"]==17868290079
         and B["original_artifact_ids_never_requested"]==[17868290079]
         and B["selected_modules"]==B["expected_prebuild_targets"]==4
         and B["selected_endpoints"]==4 and B["expected_native_compile_count"]==4
         and B["selected_object_keys_to_compute"]==3 and B["new_output_count"]==21
         and B["original_preserved_objects"]==191 and B["original_preserved_outputs"]==1337
         and B["original_saved_ledger_entries"]==6639
         and B["planned_inner_stream_passes"]==1 and B["prior_unreplayed"] is None,
         "fixed Fresh4 three-object custody contract differs")
    need(B["author_binding_pre_diagnostics"] == ORIGINAL_BINDING_PIN
         and B["local_adapter_predecessor"] == LOCAL_ADAPTER_PREDECESSOR_PIN
         and B["evidence_authentication"] == EVIDENCE_PIN
         and B["expected_preserved_object_count_after_intake"] == 194
         and B["expected_preserved_output_count_after_intake"] == 1358
         and B["optional_diagnostic_olean_copies"]["count"] == 50
         and B["optional_diagnostic_olean_copies"]["total_bytes"] == 21913168
         and B["optional_diagnostic_olean_copies"]["maximum_total_bytes"] == 33554432
         and B["optional_diagnostic_olean_copies"]["old_object_keys_recomputed"] == 0
         and B["optional_diagnostic_olean_copies"]["included_in_new_object_inventory"] is False
         and B["optional_diagnostic_olean_copies"]["included_in_new_output_files"] is False,
         "diagnostic authorization or three-object accounting differs")
    need(B["command_wall_limit_seconds"]==2640
         and B["process_virtual_memory_limit_bytes"]==2147483648
         and B["inner_decompressor_timeout_seconds"]==180
         and B["maximum_inner_payload_expansion_bytes"]==512*(1<<20)
         and B["compiler_invoked"] is False and B["kernel_replay_invoked"] is False
         and B["cache_installed"] is False and B["ledger_modified"] is False
         and B["ref_mutation_allowed"] is False and B["new_budget_granted"] is False,
         "retention boundaries differ")
    row = B["artifacts"][0]
    fd, before = open_local_regular(args.partial, row["bytes"])
    with os.fdopen(fd, "rb") as partial:
        whole = hashlib.sha256()
        count = 0
        for block in iter(lambda: partial.read(1 << 20), b""):
            whole.update(block)
            count += len(block)
        need(count == row["bytes"] and whole.hexdigest() == row["sha256"],
             "The already-materialized original partial ZIP differs")
        partial.seek(0)
        inventory, members = zip_inventory(partial)
        retain("ZIP_MEMBERS_partial.json", encoded(inventory))
        retain("ORIGINAL_PARTIAL_ZIP.json", encoded({
            "artifact": row, "local_path": args.partial,
            "zip_bytes": count, "zip_sha256": whole.hexdigest(),
            "outer_member_count": members, "acquired_by_this_adapter": False,
            "original_partial_acquisitions_before_adapter": 1}))
        records = {}
        with zipfile.ZipFile(partial) as archive:
            for name, expected in sorted(inventory.items()):
                if name == "lake.tar.zst":
                    records[name] = dict(expected, retention_path=None,
                                         inner_opened_during_outer_inventory=False)
                    continue
                raw = archive.read(name)
                need({k: pin(raw)[k] for k in ("bytes", "sha256")} == expected,
                     "Original outer readback differs")
                destination = "raw/partial/" + name + ".bin"
                records[name] = dict(retain(destination, raw), retention_path=destination)
        retain("OUTER_ARCHIVE_INDEX.json", encoded({"partial": records}))
        for field, name in (("prebuild_receipt", "w20-prebuild-verification.json"),
                            ("resource_receipt", "w20-resource-monitor.json")):
            need(FILES["raw/partial/evidence/" + name + ".bin"]
                 == {k: evidence[field][k] for k in ("bytes", "sha256", "git_blob")},
                 "Partial receipt differs from the separately authenticated original evidence")
        summary = inspect_partial(partial, inventory, cfg)
        after = os.fstat(partial.fileno())
        need((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns)
             == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns),
             "Original partial file changed during inspection")
    need(summary["current_failed_modules"] == evidence["actual_failed_modules"]
         and summary["completed_driver_rows"] == evidence["completed_rows"]
         and summary["failed_driver_rows"] == evidence["failed_rows"]
         and summary["current_module_compile_seconds"] == evidence["raw_reported_compile_costs"]
         and summary["raw_prebuild_status"] == evidence["prebuild_status"]
         and summary["raw_prebuild_errors"] == evidence["prebuild_errors"]
         and summary["resource_violations"] == evidence["resource_violations"],
         "Actual partial findings differ from original evidence custody")
    retain("INNER_PASS.json", encoded(dict(INNER_PASS)))
    elapsed = time.monotonic() - began
    need(elapsed < B["command_wall_limit_seconds"], "Local inspection exceeded the original wall allowance")
    receipt = {
        "schema": "p196-terminal16-leaf4-local-partial-inspection-v1",
        "status": "LOCAL_ORIGINAL_PARTIAL_AUTHENTICATED_NOT_ACCEPTANCE",
        "baseline_inspector": INSPECTOR_PIN, "local_adapter_predecessor": LOCAL_ADAPTER_PREDECESSOR_PIN,
        "binding": BINDING_PIN, "author_binding_pre_diagnostics": ORIGINAL_BINDING_PIN,
        "local_pin_plan": PLAN_PIN, "local_metadata_reads": LOCAL_READS,
        "external_evidence_custody": EVIDENCE_PIN,
        "historical_binding_is_preserved_without_rewriting_its_old_observations": True,
        "current_evidence_acquisitions_before_adapter": 1,
        "current_evidence_outer_passes_before_adapter": 1,
        "current_partial_acquisitions_before_adapter": 1,
        "artifact_acquisitions_by_adapter": 0,
        "evidence_archive_openings_by_adapter": 0,
        "inner_pass": dict(INNER_PASS), "authentication": FILES["AUTHENTICATION.json"],
        "diagnostic_accepted_olean_files": FILES["DIAGNOSTIC_ACCEPTED_OLEAN_FILES.json"],
        "diagnostic_only_prior_files": 50, "prior_keys_recomputed": 0,
        "current_completed_failure_history": FILES["CURRENT_FAILED_SOURCE_HISTORY.json"],
        "earlier_selected_source_failure": FILES["EARLIER_SELECTED_SOURCE_FAILURE.json"],
        "actual_elapsed_seconds": elapsed,
        "process_virtual_memory_limit_bytes": resource.getrlimit(resource.RLIMIT_AS)[0],
        "command_wall_limit_seconds": B["command_wall_limit_seconds"],
        "external_timeout_required": True, "network_calls": 0,
        "publication_calls": 0, "ref_actions": 0, "compiler_invocations": 0,
        "kernel_replay_invocations": 0, "live_cache_or_ledger_writes": 0,
        "failed_source_budget_reset": False, "acceptance_inferred": False}
    retain("LOCAL_INSPECTION_RECEIPT.json", encoded(receipt))
    manifest = {"schema": "p196-local-original-partial-retained-files-v1",
                "files": FILES, "original_partial_zip": {"path": args.partial, **row},
                "source_only_baseline": INSPECTOR_PIN,
                "publication_performed": False, "acceptance_inferred": False}
    (ROOT / "LOCAL_RETENTION.json").write_bytes(encoded(manifest))
    print(json.dumps(receipt, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as error:
        if ROOT is not None:
            (ROOT / "LOCAL_INSPECTION_FAILURE.json").write_bytes(encoded({
                "status": "LOCAL_INSPECTION_FAILED",
                "error": type(error).__name__ + ": " + str(error),
                "inner_pass": dict(INNER_PASS), "retained_files": FILES,
                "network_calls": 0, "compiler_invocations": 0,
                "cache_installed": False, "ledger_modified": False,
                "acceptance_inferred": False}))
        raise
