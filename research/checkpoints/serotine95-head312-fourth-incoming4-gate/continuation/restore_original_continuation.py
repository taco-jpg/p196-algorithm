#!/usr/bin/env python3
"""Restore original accepted modules and one authentic partial object; never invoke Lean."""
from pathlib import Path, PurePosixPath
import hashlib, io, json, re, stat, subprocess, zipfile
ORIGINAL_STANDALONE_CACHE={}

def fetch_commit(commit):
    assert is_hex(commit,40)
    exists=subprocess.run(["git","-C",str(ROOT),"cat-file","-e",commit+"^{commit}"],
        stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
    if not exists:
        subprocess.run(["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit],check=True)


def checked_member(bodies,pin):
    assert isinstance(pin,dict)
    name=str(relative(pin["member"]))
    assert name==pin["member"] and name in bodies
    assert type(pin["bytes"]) is int and is_hex(pin["sha256"],64)
    data=bodies[name]
    assert len(data)==pin["bytes"] and sha(data)==pin["sha256"],name
    return data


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


def original_standalone_zip(spec):
    binding=spec["archive"]
    cache_key=(binding["commit"],binding["path"],binding["sha256"])
    if cache_key in ORIGINAL_STANDALONE_CACHE:
        return ORIGINAL_STANDALONE_CACHE[cache_key]
    raw=bound_origin(binding)
    assert len(raw)==binding["bytes"] and sha(raw)==binding["sha256"]
    bodies={};total=0
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos=archive.infolist()
        assert 0<len(infos)<=512
        names=set()
        for info in infos:
            name=info.filename
            assert name and len(name.encode("utf-8"))<=512
            assert "\\" not in name and "\x00" not in name
            plain=name[:-1] if info.is_dir() else name
            assert str(relative(plain))==plain and ".git" not in PurePosixPath(plain).parts
            assert name not in names;names.add(name)
            assert not info.flag_bits&1
            assert info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED)
            mode=stat.S_IFMT(info.external_attr>>16)
            assert mode in (0,stat.S_IFREG,stat.S_IFDIR)
            if info.is_dir():
                assert info.file_size==0
                continue
            assert mode!=stat.S_IFDIR and 0<=info.file_size<=64*1024**2
            total+=info.file_size
            assert total<=256*1024**2
            data=archive.read(info)
            assert len(data)==info.file_size
            bodies[name]=data
    assert spec["manifest"]["member"]=="artifact-bindings.json"
    manifest=json.loads(checked_member(bodies,spec["manifest"]))
    assert manifest["head"]==spec["expected"]["source_commit"] and manifest["mode"]=="standalone"
    pins=manifest["files"]
    assert set(bodies)==set(pins)|{"artifact-bindings.json"}
    for name,pin in pins.items():
        assert str(relative(name))==name
        assert len(bodies[name])==pin["bytes"] and sha(bodies[name])==pin["sha256"],name
    ORIGINAL_STANDALONE_CACHE[cache_key]=(raw,bodies)
    return raw,bodies


def restore_additional_module(spec,closure,old):
    expected=spec["expected"];module=expected["module"]
    assert module in ADDITIONAL_MODULES and module not in old
    assert all(m in old for m in expected["imports"]), "original dependency restoration order"
    raw,bodies=original_standalone_zip(spec)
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
    assert re.findall(r"(?m)^#print axioms (.+)$",audit.decode())==expected["audit_axiom_commands"]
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
    put(EVIDENCE/"original-inputs"/Path(spec["archive"]["local_file"]).name,raw)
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
        "original_cohort_status":outcome["status"],"archive_sha256":sha(raw),
        "manifest_sha256":spec["manifest"]["sha256"],
        "accepted_module_sha256":spec["accepted_module"]["sha256"],
        "source":{"bytes":len(source),"sha256":sha(source)},"object":object_pin,
        "original_stage_receipts":receipts,"observed_axioms":audit_axioms,
        "selected_endpoints":expected["endpoints"],"canonical_replay_key":None,"trace":None,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0,
        "unused_historical_modules_not_restored":True,"ledger_written":False})
    return {"module":module,"source_bytes":len(source),"source_sha256":sha(source),
        "object_bytes":len(obj),"object_sha256":sha(obj)}



def validate_partial(spec,closure,old,progress):
    expected=spec["expected"];module=expected["module"]
    assert expected["target_index"]==3 and module not in old
    assert all(name in old for name in expected["imports"])
    raw,bodies=original_standalone_zip(spec)
    assert spec["source_member"]["member"]=="actual-target-files/"+str(module_path(module,".lean"))
    assert spec["object"]["member"]=="actual-target-files/"+str(module_path(module,".olean"))
    assert spec["audit_member"]["member"]=="actual-imported-audits/ImportedAudit3.lean.txt"
    for key,name in (("dependency_context","dependency-context.json"),
                     ("run_identity","actual-run-identity.json"),("native_result","native-attempt-result.json")):
        assert spec[key]["member"]==name
    assert spec["accepted_module"] is None and spec["cohort_receipt"] is None
    assert "accepted-modules/"+module+".json" not in bodies
    assert "accepted-targets.json" not in bodies
    source=checked_member(bodies,spec["source_member"])
    audit=checked_member(bodies,spec["audit_member"])
    obj=checked_member(bodies,spec["object"])
    for role,data in (("source",source),("audit",audit)):
        assert len(data)==expected[role]["bytes"] and sha(data)==expected[role]["sha256"]
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==expected[role]["git_blob"]
    assert [line.strip()[7:] for line in source.decode().splitlines() if line.strip().startswith("import ")]==expected["imports"]
    assert re.findall(r"(?m)^#print axioms (.+)$",audit.decode())==expected["audit_axiom_commands"]
    assert len(re.findall(r"(?m)^example\b",audit.decode()))==len(expected["endpoints"])
    object_pin={"bytes":len(obj),"sha256":sha(obj)}
    assert object_pin==spec["expected_object"]==progress["head74_completed_actions"]["object"]
    dep=json.loads(checked_member(bodies,spec["dependency_context"]))
    identity=json.loads(checked_member(bodies,spec["run_identity"]))
    outcome=json.loads(checked_member(bodies,spec["native_result"]))
    assert identity["source_commit"]==expected["source_commit"]
    assert identity["github_run_id"]==str(expected["run_id"]) and identity["github_run_attempt"]=="1"
    assert identity["mode"]=="standalone" and identity["canonical_verifier_invoked"] is False
    assert identity["canonical_ledger_written"] is False and identity["full_cohort_acceptance_present"] is False
    assert dep["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and dep["head"]==expected["source_commit"]
    assert dep["old_module_count"]==len(dep["dependencies"])==7
    assert dep["old_builds"]==dep["old_replays"]==dep["new_tool_builds"]==0
    assert dep["checker_source_commit"]==closure["runtime"]["checker_commit"]
    for role,item in closure["toolchain"].items():
        assert dep["toolchain"][role]["sha256"]==item["sha256"]
    assert {x["module"]:x["sha256"] for x in dep["standard_imports"]}=={
        x["module"]:x["sha256"] for x in closure["standard_imports"]}
    assert set(dep["dependencies"])==set(list(old)[:7])
    for name,item in dep["dependencies"].items():
        for role in ("source","object"):
            assert item[role]=={"bytes":old[name][role+"_bytes"],"sha256":old[name][role+"_sha256"]}
    direct={name:{"bytes":old[name]["object_bytes"],"sha256":old[name]["object_sha256"]} for name in expected["imports"]}
    original=progress["head74_completed_actions"]
    assert len(spec["stage_receipts"])==len(spec["stage_logs"])==len(spec["stage_started"])==3
    receipts=[];logs={}
    for i,kind in enumerate(("compile","replay","audit")):
        name="03-"+kind
        pin=spec["stage_receipts"][i];logpin=spec["stage_logs"][i];startpin=spec["stage_started"][i]
        assert pin["member"]=="stages/"+name+".json"
        assert logpin["member"]=="logs/"+name+".log"
        assert startpin["member"]=="stages/"+name+".started.json"
        data=checked_member(bodies,pin);stage=json.loads(data)
        log=checked_member(bodies,logpin);started=json.loads(checked_member(bodies,startpin))
        saved=original[{"compile":"original_compile","replay":"original_replay","audit":"failed_original_audit"}[kind]]
        assert {"name":name,**stage}==saved
        assert sha(data)==original["original_stage_receipt_bindings"][i]["sha256"]
        assert stage["module"]==module and stage["kind"]==kind
        assert stage["dependency_context_sha256"]==sha(checked_member(bodies,spec["dependency_context"]))
        assert stage["direct_dependency_bindings"]==direct
        assert stage["address_space_limit_bytes"]==CAP and len(stage["cpu_affinity"])==1
        assert stage["timed_out"] is False and stage["interrupted"] is False
        assert 0<=stage["elapsed_seconds"]<=BUDGET and 0<=stage["aggregate_wall_seconds"]<=BUDGET
        assert stage["source_hashes_before"]==stage["source_hashes_after"]
        assert stage["source_hashes_before"][module]==expected["source"]["sha256"]
        assert stage["object_hashes_after"][module]==object_pin
        for other,value in stage["object_hashes_before"].items():
            if other!=module: assert stage["object_hashes_after"][other]==value
        if kind=="compile":
            assert stage["object_hashes_before"][module] is None
            command=[dep["toolchain"]["lean"]["path"],*FLAGS,"-o",str(module_path(module,".olean")),str(module_path(module,".lean"))]
        elif kind=="replay":
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            command=[dep["toolchain"]["checker"]["path"],"-v",module]
        else:
            assert stage["object_hashes_before"]==stage["object_hashes_after"]
            command=[dep["toolchain"]["lean"]["path"],*FLAGS,"ImportedAudit3.lean"]
        assert stage["command"]==command
        for key in ("command","cwd","environment","module","kind","source_hashes_before","object_hashes_before","direct_dependency_bindings"):
            assert started[key]==stage[key]
        assert started["source_sha256"]==expected["source"]["sha256"]
        assert 0<started["timeout_seconds"]<=BUDGET
        assert stage["environment"]["LEAN_PATH"]==stage["cwd"]
        for key in ("LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"):
            assert stage["environment"][key]=="1"
        assert stage["log_sha256"]==sha(log)
        if kind!="audit":
            assert stage["status"]=="PASS" and stage["returncode"]==0
            assert stage["failure"] is None and stage["warning_seen"] is False
            assert not re.search(r"(?im)\bwarning\s*:|declaration uses ['\"]sorry",log.decode("utf-8"))
        else:
            assert stage["status"]=="FAILED" and stage["returncode"]!=0
        receipts.append({"name":name,"sha256":sha(data),"status":stage["status"]})
        logs[kind]=log.decode("utf-8")
    assert receipts==original["original_stage_receipt_bindings"]
    assert outcome["status"]=="FAILED" and outcome["mode"]=="standalone"
    accepted_names=[x["module"] for x in progress["accepted_modules"]]
    assert outcome["completed_modules"]==accepted_names and module not in outcome["completed_modules"]
    assert outcome["native_stage_count"]==len(outcome["receipts"])==9
    assert outcome["receipts"]==[s for a in progress["accepted_modules"] for s in a["stage_receipts"]]+receipts
    assert set(outcome["produced_objects"])==set(accepted_names+[module])
    assert outcome["produced_objects"][module]==object_pin
    for item in progress["accepted_modules"]:
        assert outcome["produced_objects"][item["module"]]==item["object"]
    untouched=progress["head749_original_descriptor"]["module"]
    assert untouched not in outcome["produced_objects"] and untouched not in outcome["completed_modules"]
    assert "actual-target-files/"+str(module_path(untouched,".olean")) not in bodies
    assert not any(name.startswith("stages/04-") for name in bodies)
    compile_axioms=observed_axioms(logs["compile"])
    assert set(compile_axioms)==set(expected["endpoints"])
    review=bound_origin(spec["intake_review"])
    for suffix,data in ((".lean",source),(".olean",obj)):
        dest=CONTEXT/module_path(module,suffix);put(dest,data);dest.chmod(0o444)
    record_name="original-partial/"+module
    for pin in [spec[n] for n in ("manifest","source_member","audit_member","dependency_context","run_identity","native_result")]+spec["stage_receipts"]+spec["stage_logs"]+spec["stage_started"]:
        put(EVIDENCE/record_name/relative(pin["member"]),checked_member(bodies,pin))
    put(EVIDENCE/"original-inputs"/Path(spec["archive"]["local_file"]).name,raw)
    put(EVIDENCE/record_name/"intake-review.json",review)
    result={"status":"ORIGINAL_COMPILE_REPLAY_PASS_AUDIT_NOT_ACCEPTED",
        "module":module,"object":object_pin,"source":{"bytes":len(source),"sha256":sha(source)},
        "original_run_id":expected["run_id"],"original_head":expected["source_commit"],
        "original_source_packet_commit":expected["original_source_packet_commit"],
        "original_dependency_context_sha256":sha(checked_member(bodies,spec["dependency_context"])),
        "original_checker":dep["toolchain"]["checker"],"compile_axioms":compile_axioms,
        "original_stage_receipts":receipts,"original_stage_receipt_files":[
            {"name":pin["member"],"local_evidence_path":record_name+"/"+pin["member"],"bytes":pin["bytes"],"sha256":pin["sha256"]}
            for pin in spec["stage_receipts"]],
        "original_archive":spec["archive"],"original_manifest":spec["manifest"],
        "original_intake_review":spec["intake_review"],"original_cohort_status":"FAILED",
        "prior_accepted_module_receipt":None,"trace":None,"canonical_replay_key":None,
        "new_compilations":0,"new_replays":0,"new_mathematical_credit":0}
    record("original-partial-restoration.json",result)
    return result

def restore(here,context,evidence,closure,old,contract,expected_targets,progress,helpers):
    global HERE,CONTEXT,EVIDENCE,ROOT,ADDITIONAL_MODULES
    HERE=here;CONTEXT=context;EVIDENCE=evidence;ROOT=helpers["root"]
    for name in ("sha","check","put","git","module_path","observed_axioms","record","relative","is_hex"):
        globals()[name]=helpers[name]
    globals()["ALLOWED"]=helpers["allowed"];globals()["FLAGS"]=helpers["flags"]
    globals()["CAP"]=helpers["cap"];globals()["BUDGET"]=helpers["budget"]
    assert contract["schema"]=="p196-head74-head749-original-progress-intake-v1"
    assert contract["ready"] is True
    assert contract["status"]=="ORIGINAL_BYTES_INDEPENDENTLY_ACCEPTED_FOR_CONTINUATION"
    assert contract["original_run"]==progress["original_run"]
    assert contract["original_job_id"]==160179366658 and contract["original_cohort_status"]=="FAILED"
    assert contract["evidence_artifact"]=={
        "id":17857589797,"bytes":8800225,
        "sha256":"f0395ca3c56bc01c30db1fb3ea1918cbc1ee6a9927045e79dcd458801a90a465","format":"zip"}
    assert is_hex(contract["actual_carrier_commit"],40) and is_hex(contract["actual_intake_commit"],40)
    specs=contract["accepted_modules"];partial=contract["partial_module"]
    assert len(specs)==2 and [s["expected"] for s in specs]+[partial["expected"]]==expected_targets[:3]
    assert contract["unattempted_module"]==expected_targets[3]
    ADDITIONAL_MODULES=[x["module"] for x in expected_targets[:2]]
    all_specs=specs+[partial]
    archive=all_specs[0]["archive"];review=all_specs[0]["intake_review"]
    assert archive["bytes"]==8800225 and archive["sha256"]==contract["evidence_artifact"]["sha256"]
    assert archive["commit"]==contract["actual_carrier_commit"]
    assert archive["format"]=="zip"
    assert review["commit"]==contract["actual_intake_commit"]
    assert all(s["archive"]==archive and s["intake_review"]==review for s in all_specs)
    actual_review=json.loads(bound_origin(review))
    assert actual_review["schema"]=="p196-head74-continuation-independent-original-intake-v1"
    assert actual_review["status"]=="PASS" and actual_review["checks_failed"]==0 and actual_review["blockers"]==[]
    assert actual_review["original_run_id"]==51812133932
    assert actual_review["original_head"]==expected_targets[0]["source_commit"]
    assert actual_review["original_cohort_status"]=="FAILED"
    assert actual_review["accepted_modules"]==ADDITIONAL_MODULES
    assert actual_review["partial_module"]==partial["expected"]["module"]
    assert actual_review["partial_completed_stages"]==["compile","replay"]
    assert actual_review["partial_full_acceptance"] is False
    additions={}
    for spec,accepted in zip(specs,progress["accepted_modules"]):
        assert spec["expected_object"]==accepted["object"]
        item=restore_additional_module(spec,closure,old)
        assert {"bytes":item["object_bytes"],"sha256":item["object_sha256"]}==accepted["object"]
        _,bodies=original_standalone_zip(spec)
        assert json.loads(checked_member(bodies,spec["accepted_module"]))==accepted
        old[item["module"]]=item;additions[item["module"]]=item
    resumed=validate_partial(partial,closure,old,progress)
    return additions,resumed
