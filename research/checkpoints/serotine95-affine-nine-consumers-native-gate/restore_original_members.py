#!/usr/bin/env python3
"""Restore five already-intaken original modules from immutable Git members; no proof commands."""
from pathlib import Path, PurePosixPath
import hashlib, json, re, subprocess

ADDITIONAL_MODULES=[
 "P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary",
 "P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage",
 "P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal",
 "P196.Actual196NongrowthAdjacency.ReturnedNineFourteenIncomingProfile",
 "P196.Actual196NongrowthAdjacency.NineFourteenTenTwoIncomingProfile"
]
FOUNDATION="P196.Foundations.LychrelDigitSums"

def fetch_commit(commit):
    assert is_hex(commit,40)
    exists=subprocess.run(["git","-C",str(ROOT),"cat-file","-e",commit+"^{commit}"],
        stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
    if not exists:
        subprocess.run(["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit],check=True)

def bound_origin(binding):
    assert isinstance(binding,dict)
    assert is_hex(binding["commit"],40) and is_hex(binding["git_blob"],40)
    assert is_hex(binding["sha256"],64) and type(binding["bytes"]) is int
    path=HERE/relative(binding["local_file"])
    check(path,binding["sha256"],binding["bytes"])
    fetch_commit(binding["commit"])
    origin=binding["commit"]+":"+str(relative(binding["path"]))
    assert git("rev-parse",origin).decode().strip()==binding["git_blob"]
    data=git("show",origin)
    assert data==path.read_bytes()
    return data

def checked_member(bodies,pin):
    assert isinstance(pin,dict)
    name=str(relative(pin["member"]))
    assert name==pin["member"] and name in bodies
    assert type(pin["bytes"]) is int and is_hex(pin["sha256"],64)
    data=bodies[name]
    assert len(data)==pin["bytes"] and sha(data)==pin["sha256"],name
    return data

def stored_original_members(spec):
    report=json.loads(bound_origin(spec["intake_review"]))
    assert report["checks_failed"]==0 and report["blockers"]==[]
    for item in spec["intake_assertions"]:
        value=report
        for key in item["path"]:
            value=value[key]
        assert value==item["value"]
    inventory=json.loads(bound_origin(spec["file_manifest"]))
    transport=json.loads(bound_origin(spec["transport_receipt"]))
    for value in (inventory,transport):
        assert value["original"]==spec["original"]
        assert value["original_archive_bytes"]==spec["archive"]["bytes"]
        assert value["original_archive_sha256"]==spec["archive"]["sha256"]
        assert value["computed_original_zip_git_blob"]==spec["archive"]["computed_git_blob"]
        assert value["original_zip_git_blob"] is None and value["original_zip_path"] is None
        assert value["original_artifact_acquisitions"]==spec["archive"]["original_artifact_acquisitions"]
    assert spec["archive"]["whole_blob_stored"] is False
    assert transport["status"]=="ORIGINAL_BYTES_VERIFIED_FOR_IMMUTABLE_CARRIER"
    assert transport["all_original_bytes_preserved"] is True
    assert transport["all_original_member_crc_and_manifest_pins_verified"] is True
    assert transport["original_zip_verified"] is True and transport["proof_native_commands"]==0
    assert transport["carrier_prefix"]==spec["carrier"]["prefix"]
    bodies={}
    for item in spec["members"]:
        name=str(relative(item["member"]))
        assert name not in bodies and item["commit"]==spec["carrier"]["commit"]
        assert item["path"]==spec["carrier"]["prefix"]+"/members/"+name
        saved=inventory["files"]["members/"+name]
        assert saved["role"]=="unchanged-original-zip-member"
        for field in ("bytes","sha256","git_blob"):
            assert item[field]==saved[field]
        bodies[name]=bound_origin(item)
    manifest=json.loads(checked_member(bodies,spec["manifest"]))
    assert manifest["head"]==spec["original"]["head_sha"] and manifest["mode"]=="standalone"
    for item in spec["members"]:
        if item["member"]!="artifact-bindings.json":
            original=manifest["files"][item["member"]]
            assert original=={"bytes":item["bytes"],"sha256":item["sha256"]}
    return bodies

def restore_additional_module(spec,closure,old):
    expected=spec["expected"];module=expected["module"]
    assert module in ADDITIONAL_MODULES and module not in old
    assert all(m in old for m in expected["imports"]), "original dependency restoration order"
    bodies=stored_original_members(spec)
    index=expected["target_index"];prefix=str(index).zfill(2)
    source_name="actual-target-files/"+str(module_path(module,".lean"))
    object_name="actual-target-files/"+str(module_path(module,".olean"))
    assert spec["source_member"]["member"]==source_name
    assert spec["object"]["member"]==object_name
    assert spec["audit_member"]["member"]=="actual-imported-audits/ImportedAudit"+str(index)+".lean.txt"
    assert spec["accepted_module"]["member"]=="accepted-modules/"+module+".json"
    assert spec["dependency_context"]["member"]=="dependency-context.json"
    assert spec["run_identity"]["member"]=="actual-run-identity.json"
    assert spec["native_result"]["member"]=="native-attempt-result.json"
    source=checked_member(bodies,spec["source_member"])
    audit=checked_member(bodies,spec["audit_member"])
    obj=checked_member(bodies,spec["object"])
    for role,data in (("source",source),("audit",audit)):
        assert len(data)==expected[role]["bytes"] and sha(data)==expected[role]["sha256"]
        actual_blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        assert actual_blob==expected[role]["git_blob"]
    assert [line.strip()[7:] for line in source.decode().splitlines()
            if line.strip().startswith("import ")]==expected["source_imports"]
    assert len(re.findall(r"(?m)^example\b",audit.decode()))==len(expected["endpoints"])
    assert re.findall(r"(?m)^#print axioms (.+)$",audit.decode())==expected["endpoints"]
    object_pin={"bytes":len(obj),"sha256":sha(obj)}
    accepted=json.loads(checked_member(bodies,spec["accepted_module"]))
    dep=json.loads(checked_member(bodies,spec["dependency_context"]))
    identity=json.loads(checked_member(bodies,spec["run_identity"]))
    outcome=json.loads(checked_member(bodies,spec["native_result"]))
    head=expected["source_commit"]
    assert identity["source_commit"]==head
    assert identity["github_run_id"]==str(expected["run_id"]) and identity["github_run_attempt"]=="1"
    assert identity["mode"]=="standalone"
    assert identity["canonical_verifier_invoked"] is False and identity["canonical_ledger_written"] is False
    assert accepted["status"]=="STANDALONE_ACCEPTED_MODULE" and accepted["module"]==module
    assert accepted["source_commit"]==head
    assert accepted["original_source_packet_commit"]==expected["original_source_packet_commit"]
    assert accepted["source_sha256"]==expected["source"]["sha256"]
    assert accepted["source_bytes"]==expected["source"]["bytes"]
    assert accepted["object"]==object_pin and accepted["endpoints"]==expected["endpoints"]
    assert accepted["explicit_imported_types"]==len(expected["endpoints"])
    assert accepted["trace"] is None and accepted["canonical_replay_key"] is None
    assert accepted["old_module_builds"]==accepted["old_module_replays"]==0
    assert accepted["canonical_verifier_invoked"] is False and accepted["ledger_written"] is False
    assert dep["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and dep["head"]==head
    assert dep["old_module_count"]==len(dep["dependencies"])
    assert dep["old_builds"]==dep["old_replays"]==dep["new_tool_builds"]==0
    assert dep["checker_source_commit"]==closure["runtime"]["checker_commit"]
    for name,item in old.items():
        if name in dep["dependencies"]:
            for role in ("source","object"):
                assert dep["dependencies"][name][role]=={
                    "bytes":item[role+"_bytes"],"sha256":item[role+"_sha256"]}
    for role,item in closure["toolchain"].items():
        assert dep["toolchain"][role]["sha256"]==item["sha256"]
    assert accepted["checker"]==dep["toolchain"]["checker"]
    assert accepted["dependency_context_sha256"]==sha(checked_member(bodies,spec["dependency_context"]))
    assert {v["module"]:v["sha256"] for v in dep["standard_imports"]}=={
        v["module"]:v["sha256"] for v in closure["standard_imports"]}
    direct={m:{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]}
        for m in expected["imports"]}
    receipts=[];logs={}
    for i,kind in enumerate(("compile","replay","audit")):
        name=prefix+"-"+kind
        pin=spec["stage_receipts"][i];logpin=spec["stage_logs"][i];started_pin=spec["stage_started"][i]
        assert pin["member"]=="stages/"+name+".json"
        assert logpin["member"]=="logs/"+name+".log"
        assert started_pin["member"]=="stages/"+name+".started.json"
        raw_stage=checked_member(bodies,pin)
        stage=json.loads(raw_stage);started=json.loads(checked_member(bodies,started_pin))
        log=checked_member(bodies,logpin)
        assert stage["status"]=="PASS" and stage["returncode"]==0
        assert stage["module"]==module and stage["kind"]==kind
        assert stage["timed_out"] is False and stage["interrupted"] is False
        assert stage["failure"] is None and stage["warning_seen"] is False
        assert stage["address_space_limit_bytes"]==CAP and len(stage["cpu_affinity"])==1
        assert 0<=stage["elapsed_seconds"]<=BUDGET and 0<=stage["aggregate_wall_seconds"]<=BUDGET
        assert stage["dependency_context_sha256"]==accepted["dependency_context_sha256"]
        assert stage["direct_dependency_bindings"]==direct
        assert stage["source_hashes_before"]==stage["source_hashes_after"]
        assert stage["source_hashes_before"][module]==expected["source"]["sha256"]
        assert stage["object_hashes_after"][module]==object_pin
        for other,pin_before in stage["object_hashes_before"].items():
            if other!=module:
                assert stage["object_hashes_after"][other]==pin_before
        if kind=="compile":
            assert stage["object_hashes_before"][module] is None
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"-o",
                str(module_path(module,".olean")),str(module_path(module,".lean"))]
        elif kind=="replay":
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["checker"]["path"],"-v",module]
        else:
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            expected_command=[dep["toolchain"]["lean"]["path"],*FLAGS,"ImportedAudit"+str(index)+".lean"]
        assert stage["command"]==expected_command
        for key in ("command","cwd","environment","module","kind","source_hashes_before",
                    "object_hashes_before","direct_dependency_bindings"):
            assert started[key]==stage[key]
        assert started["source_sha256"]==expected["source"]["sha256"]
        assert 0<started["timeout_seconds"]<=BUDGET
        assert stage["environment"]["LEAN_PATH"]==stage["cwd"]
        for key in ("LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"):
            assert stage["environment"][key]=="1"
        assert stage["log_sha256"]==sha(log)
        assert not re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry",log.decode("utf-8"))
        receipts.append({"name":name,"sha256":sha(raw_stage),"status":"PASS"})
        logs[kind]=log.decode("utf-8")
    assert accepted["stage_receipts"]==receipts
    compile_axioms=observed_axioms(logs["compile"])
    audit_axioms=observed_axioms(logs["audit"])
    assert set(compile_axioms)==set(expected["endpoints"])
    assert compile_axioms==audit_axioms==accepted["observed_axioms"]
    assert outcome["status"] in ("FAILED","STANDALONE_ACCEPTED_ALL_TARGETS")
    assert outcome["status"]==spec["original_cohort_status"]
    assert module in outcome["completed_modules"]
    assert outcome["produced_objects"][module]==object_pin
    assert outcome["native_stage_count"]==len(outcome["receipts"])>=3*index
    assert outcome["receipts"][3*(index-1):3*index]==receipts
    cohort_present="accepted-targets.json" in bodies
    if cohort_present:
        assert isinstance(spec["cohort_receipt"],dict)
        assert spec["cohort_receipt"]["member"]=="accepted-targets.json"
        cohort=json.loads(checked_member(bodies,spec["cohort_receipt"]))
        assert cohort["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS"
        assert cohort["source_commit"]==head
        if "original_source_packet_commits" in cohort:
            assert "original_source_packet_commit" not in cohort
            source_origins=cohort["original_source_packet_commits"]
            assert isinstance(source_origins,dict)
            assert set(source_origins)==set(cohort["modules"])
            assert all(is_hex(origin,40) for origin in source_origins.values())
            assert source_origins[module]==expected["original_source_packet_commit"]
            for original_module,original_receipt in cohort["modules"].items():
                assert original_receipt["original_source_packet_commit"]==source_origins[original_module]
        else:
            assert cohort["original_source_packet_commit"]==expected["original_source_packet_commit"]
            for original_receipt in cohort["modules"].values():
                assert original_receipt["original_source_packet_commit"]==cohort["original_source_packet_commit"]
        assert cohort["modules"][module]==accepted
        assert cohort["endpoint_count"]==cohort["explicit_imported_types"]
        assert cohort["endpoint_count"]==sum(len(v["endpoints"]) for v in cohort["modules"].values())
        assert cohort["old_module_builds"]==cohort["old_module_replays"]==0
        assert cohort["canonical_verifier_invoked"] is False and cohort["canonical_replay_ledger_used"] is False
    else:
        assert spec["cohort_receipt"] is None
    if outcome["status"]=="STANDALONE_ACCEPTED_ALL_TARGETS":
        assert cohort_present
    review_raw=bound_origin(spec["intake_review"])
    assert isinstance(json.loads(review_raw),dict)
    for suffix,data in ((".lean",source),(".olean",obj)):
        dest=CONTEXT/module_path(module,suffix)
        put(dest,data);dest.chmod(0o444)
    record_name="original-additional/"+module
    record("original-inputs/"+module+".provenance.json",{
        "schema":"p196-affine-nine-intaken-member-reference-v1",
        "status":"PREVIOUSLY_INTAKEN_ORIGINAL_MEMBERS_RESTORED",
        "module":module,"original":spec["original"],"carrier":spec["carrier"],
        "archive_identity":spec["archive"],"genuine_intake_review":spec["intake_review"],
        "current_archive_reconstruction":False,"current_intake_invocations":0,
        "original_endpoint_requests":0,"proof_native_commands":0,
        "whole_zip_stored":False,"trace":None,"canonical_replay_key":None})
    put(EVIDENCE/record_name/"intake-review.json",review_raw)
    selected=[spec[n] for n in ("manifest","accepted_module","source_member","audit_member",
        "dependency_context","run_identity","native_result")]
    selected+=spec["stage_receipts"]+spec["stage_logs"]+spec["stage_started"]
    if spec["cohort_receipt"] is not None: selected.append(spec["cohort_receipt"])
    for pin in selected:
        put(EVIDENCE/record_name/relative(pin["member"]),checked_member(bodies,pin))
    record("original-additional-restoration/"+module+".json",{
        "status":"RESTORED_ORIGINAL_STANDALONE_ACCEPTED_MODULE",
        "module":module,"original_run_id":expected["run_id"],"original_head":head,
        "original_cohort_status":outcome["status"],"archive_sha256":spec["archive"]["sha256"],
        "manifest_sha256":spec["manifest"]["sha256"],
        "accepted_module_sha256":spec["accepted_module"]["sha256"],
        "source":{"bytes":len(source),"sha256":sha(source)},"object":object_pin,
        "original_stage_receipts":receipts,"observed_axioms":audit_axioms,
        "selected_endpoints":expected["endpoints"],"canonical_replay_key":None,"trace":None,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "unused_historical_modules_not_restored":True,"ledger_written":False})
    return {"module":module,"source_bytes":len(source),"source_sha256":sha(source),
        "object_bytes":len(obj),"object_sha256":sha(obj)}

def restore(here,context,evidence,closure,old,helpers):
    global HERE,CONTEXT,EVIDENCE,ROOT,sha,digest,git,check,put,record,relative,is_hex,module_path,observed_axioms,ALLOWED,FLAGS,CAP,BUDGET
    HERE=Path(here);CONTEXT=Path(context);EVIDENCE=Path(evidence)
    assert HERE.resolve()==Path(__file__).resolve().parent
    for name in ("ROOT","sha","digest","git","check","put","record","relative","is_hex",
                 "module_path","observed_axioms","ALLOWED","FLAGS","CAP","BUDGET"):
        globals()[name]=helpers[name]
    assert set(old)=={FOUNDATION}
    descriptor=json.loads((HERE/"ADDITIONAL_ORIGINAL_IMPORTS.json").read_text())
    assert descriptor["schema"]=="p196-affine-nine-original-member-restoration-v1"
    assert descriptor["status"]=="BOUND_PREVIOUSLY_INTAKEN_ORIGINAL_BYTES"
    assert descriptor["selected_modules"]==ADDITIONAL_MODULES
    assert descriptor["new_original_acquisitions"]==descriptor["new_intake_invocations"]==descriptor["new_proof_commands"]==0
    assert descriptor["whole_archive_reconstruction"] is False
    specs=descriptor["modules"]
    assert [s["expected"]["module"] for s in specs]==ADDITIONAL_MODULES
    restored={}
    for spec in specs:
        module=spec["expected"]["module"]
        item=restore_additional_module(spec,closure,old)
        assert module not in old and item["module"]==module
        old[module]=item;restored[module]=item
    assert set(old)=={FOUNDATION,*ADDITIONAL_MODULES}
    record("original-five-additional-dependencies.json",{
        "status":"REUSED_FIVE_PREVIOUSLY_INTAKEN_ORIGINAL_OBJECTS",
        "modules":ADDITIONAL_MODULES,
        "descriptor_sha256":digest(HERE/"ADDITIONAL_ORIGINAL_IMPORTS.json"),
        "restorer_sha256":digest(Path(__file__)),
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "original_endpoint_requests":0,"new_intake_invocations":0,
        "archive_reconstruction":False,"context_trace_written":False,"ledger_written":False})
    return restored
