#!/usr/bin/env python3
"""Data-only addition of two immutable accepted pairs to the exact316 base."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="18b0c1ad14c8f8b3bfe492892350eb08d9d1ca76"
ROOT_ADMISSION_BLOB="2f945ce21ba206fcf82afa54dc099e3b5c45fa7e"
ROOT_ADMISSION_SHA="c0327444e91ff7663587a05954eefc5cf12a7adb887f51d323271cb2ff137805"
MANIFEST_SHA="b3769bf98748dfc5a6c2ff3983e0cfaffb30bbc368e71ce8f33abb592b139efb"
OLD_REGISTRY_SHA="0b007e5b27ae5ad2f396cfd7b6bbaa1b97926ac772df3e48f492a15e7993b388"
NEW_REGISTRY_SHA="ef61fab4bd5053595445dc20eb7d485f2c860dace8a780e4c0d46642cbb75610"
BUNDLE_SHA="c1d3dcebe1772bffa7df4270d1776bd3bfc79f213071ae1f3d2e779868645ec9"
BUNDLE_BYTES=4569813
BASE_RAW_BYTES=185770666
ADDED_RAW_BYTES=2341784
TOTAL_RAW_BYTES=188112450
EVIDENCE_RAW_BYTES=9472117
EVIDENCE_RECORD_COUNT=170
ORIGINAL_SOURCE="9528d93c33b84ddd2aa530549b8cb0affbced801"
OBSERVER_SOURCE="78a3b2bfbba49a8d97abda328a177bb81c5c1333"
ROOT_GROUPS={
 "thirteen":{"module":"P196.NeutralNineCap.EightBulkNineThirteenTail",
  "records":144,"manifest_records":647,"endpoints":5,"failed_exit_code":1},
 "fourteen_one":{"module":"P196.NeutralNineCap.EightBulkFourteenOneArithmetic",
  "records":138,"manifest_records":641,"endpoints":2,"failed_exit_code":-9}}

def digest(body):
    return hashlib.sha256(body).hexdigest()

def git_blob(body):
    return hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()

def safe(name):
    p=PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts and "\\" not in name
    assert p.as_posix()==name
    return p

def read_control(path,wanted):
    path=Path(path)
    assert not path.is_symlink() and stat.S_ISREG(path.stat().st_mode)
    body=path.read_bytes()
    assert digest(body)==wanted
    return body

def fetch_blob(pin):
    assert re.fullmatch(r"[0-9a-f]{40}",pin["blob"])
    assert 0<pin["bytes"]<=2*1024**2
    url="https://api.github.com/repos/"+REPOSITORY+"/git/blobs/"+pin["blob"]
    headers={"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
             "User-Agent":"p196-exact-accepted316-to318-data-hydration"}
    token=os.environ.get("GH_TOKEN")
    if token:
        headers["Authorization"]="Bearer "+token
    request=urllib.request.Request(url,headers=headers)
    limit=2*pin["bytes"]+65536
    with urllib.request.urlopen(request,timeout=60) as response:
        assert response.status==200
        wire=response.read(limit+1)
    assert len(wire)<=limit
    value=json.loads(wire)
    assert value["sha"]==pin["blob"] and value["size"]==pin["bytes"]
    assert value["encoding"]=="base64"
    body=base64.b64decode("".join(value["content"].split()),validate=True)
    assert len(body)==pin["bytes"] and digest(body)==pin["sha256"]
    assert git_blob(body)==pin["blob"]
    return body

def bounded_decode(record):
    assert record["encoding"]=="zlib-base64"
    assert 0<=record["bytes"]<=EVIDENCE_RAW_BYTES
    encoded=base64.b64decode(record["data"],validate=True)
    stream=zlib.decompressobj()
    body=stream.decompress(encoded,record["bytes"]+1)
    assert stream.eof and not stream.unconsumed_tail and not stream.unused_data
    assert len(body)==record["bytes"] and digest(body)==record["sha256"]
    return body

def registry_members(registry,count):
    assert registry["count"]==len(registry["pairs"])==count
    modules={};expected={}
    for binding in registry["pairs"]:
        name=binding["module"]
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name) and name not in modules
        modules[name]=binding
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+extension
            wanted=binding[kind+"_sha256"]
            assert re.fullmatch(r"[0-9a-f]{64}",wanted) and rel not in expected
            safe(rel)
            expected[rel]=(name,kind,wanted)
    return modules,expected

def inventory(root,expected):
    assert root.is_dir() and not root.is_symlink()
    assert root==root.resolve(strict=True)
    observed=set()
    for path in root.rglob("*"):
        st=path.lstat()
        assert not stat.S_ISLNK(st.st_mode)
        if stat.S_ISDIR(st.st_mode):
            continue
        assert stat.S_ISREG(st.st_mode)
        observed.add(path.relative_to(root).as_posix())
    assert observed==set(expected)
    bindings=[];identities={};total=0
    for rel,(module,kind,wanted) in sorted(expected.items()):
        path=root/safe(rel)
        st=path.lstat()
        assert stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode)==0o444
        assert st.st_nlink==1
        body=path.read_bytes()
        assert len(body)==st.st_size and digest(body)==wanted
        identities[rel]=(st.st_dev,st.st_ino,st.st_size,stat.S_IMODE(st.st_mode),st.st_nlink)
        total+=len(body)
        bindings.append({"path":rel,"module":module,"kind":kind,"sha256":wanted,
                         "bytes":len(body),"mode":0o444})
    return bindings,identities,total

def evidence_pin(cache,pin):
    body=cache[pin.get("evidence_sha256",pin["sha256"])]
    assert len(body)==pin["bytes"] and digest(body)==pin["sha256"]
    if "blob" in pin:
        assert git_blob(body)==pin["blob"]
    return body

def verify_original_group(packet,manifest,cache,group,admission,old,new):
    g=packet["groups"][group];fixed=ROOT_GROUPS[group]
    assert g==manifest["groups"][group]
    matches=[x for x in admission["groups"] if x["group"]==group]
    assert len(matches)==1
    admitted=matches[0]
    assert admitted==g["root_admission_group"] and admitted["admitted"] is True
    assert admitted["module"]==fixed["module"] and admitted["module"] in new
    assert g["original_generation"]=="05" and g["original_group"]==group
    assert g["original_run_id"]==51735868677 and g["original_run_attempt"]==1
    assert g["original_source_commit"]==ORIGINAL_SOURCE
    assert g["original_master_status"]=="failed" and g["input_count"]==312
    assert g["computed_git_identities_are_not_standalone_publication_claims"] is True
    records=g["records"]
    assert len(records)==g["record_count"]==fixed["records"]
    for path,wanted in records.items():
        safe(path)
        assert wanted in cache and digest(cache[wanted])==wanted
    prefix="_temp/p196-hosted-registry-continuation05/"
    cp=prefix+"controls/"
    gp=prefix+"outputs/hosted_registry_continuation05_"+group+"_attempt01/"
    assert g["original_control_prefix"]==cp and g["original_gate_prefix"]==gp
    controls=g["original_controls"]
    assert controls["count"]==len(controls["files"])==112
    assert {path[len(cp):] for path in records if path.startswith(cp)}==set(controls["files"])
    for rel,wanted in controls["files"].items():
        safe(rel)
        raw=cache[records[cp+rel]]
        assert len(raw)==wanted["bytes"] and digest(raw)==wanted["sha256"]
        assert git_blob(raw)==wanted["computed_git_blob_identity"]
    def original(path):
        return json.loads(cache[records[path]])
    def public_pin(pin):
        return {key:pin[key] for key in ("blob","sha256","bytes")}
    plan=original(cp+"plans/"+group+".json")
    master=original(gp+"strict-object-verification.json")
    driver=original(prefix+"driver-result-"+group+".json")
    primary=json.loads(evidence_pin(cache,g["primary"]))
    observation=json.loads(evidence_pin(cache,g["observation"]))
    execution=json.loads(evidence_pin(cache,g["observer_execution"]))
    assert public_pin(g["primary"])==admitted["independent_primary_review"]
    assert public_pin(g["observation"])==admitted["observation"]
    assert public_pin(g["observer_execution"])==admitted["observer_execution"]
    assert public_pin(g["source_compact"])==admitted["compact"]
    assert g["source_compact"]["body_embedded"] is False
    assert g["source_compact"]["all_original_compact_members_embedded"] is True
    assert primary["schema"]=="p196.original05.hosted-observer.remote-primary-binding.v1"
    assert primary["status"]=="REMOTE_COMPACT_AND_ORIGINAL_RECEIPT_BINDING_PASS_NO_ADMISSION"
    assert primary["group"]==group and primary["acceptance_delta"]==0
    assert primary["proof_or_project_helper_calls"]==0
    assert primary["compact_records"]==fixed["records"]
    assert primary["exact_frozen_control_records"]==112
    assert set(primary["decoded_record_bindings"])==set(records)
    for path,pin in primary["decoded_record_bindings"].items():
        raw=cache[records[path]]
        assert digest(raw)==pin["sha256"]==records[path]
        assert len(raw)==pin["bytes"] and git_blob(raw)==pin["blob"]
    assert len(primary["completed_triples"])==1
    bound=primary["completed_triples"][0]
    assert bound["module"]==admitted["module"]
    assert bound["endpoints"]==admitted["endpoints"]
    assert primary["endpoint_count"]==fixed["endpoints"]
    assert primary["original_status"]=="failed"
    assert g["failed_or_unattempted"]==[primary["failure"]["module"]]+primary["unattempted"]
    report_records=g["report_records"]
    assert len(report_records)==11
    assert set(report_records)==set(primary["report_files"])
    for filename,pin in report_records.items():
        safe(filename)
        assert public_pin(pin)==primary["report_files"][filename]
        if filename=="ORIGINAL_COMPACT.json":
            assert pin["body_embedded"] is False and pin["reference_only"] is True
            assert public_pin(pin)==public_pin(g["source_compact"])
        else:
            assert pin["body_embedded"] is True and pin["reconstructed"] is False
            evidence_pin(cache,pin)
    assert public_pin(report_records["ORIGINAL_OBSERVATION.json"])==public_pin(g["observation"])
    assert public_pin(report_records["EXECUTION.json"])==public_pin(g["observer_execution"])
    transport=json.loads(evidence_pin(cache,report_records["REPORT_TRANSPORT.json"]))
    assert transport["original_source"]==ORIGINAL_SOURCE
    assert transport["original_run"]==51735868677 and transport["original_attempt"]==1
    assert transport["lossless"] is True and transport["proof_invocations"]==0
    assert transport["acceptance_delta"]==0
    assert set(transport["records"])==set(report_records)-{"REPORT_TRANSPORT.json"}
    for filename,pin in transport["records"].items():
        report_pin=report_records[filename]
        assert pin["sha256"]==report_pin["sha256"] and pin["bytes"]==report_pin["bytes"]
        assert pin["encoding"]=="identity" and pin["file"]==filename
    assert execution["schema"]=="p196.original05.hosted-observer-execution.v1"
    assert execution["status"]=="DATA_ONLY_OBSERVER_EXIT0_ORIGINAL_BYTES_PRESERVED"
    assert execution["observer_process_exit_code"]==0 and execution["observer_wall_timeout"] is False
    assert execution["observer_invocation_count"]==1 and execution["acceptance_delta"]==0
    assert execution["root_admission_required"] is True
    assert execution["original_outcomes_modified"] is False
    assert execution["compiler_checker_replay_audit_controller_hydrator_calls"]==0
    assert execution["original_run_id"]==51735868677 and execution["original_run_attempt"]==1
    assert execution["original_source_commit"]==ORIGINAL_SOURCE
    assert execution["wrapper_run_id"]==51742437628 and execution["wrapper_run_attempt"]==1
    assert execution["wrapper_source_commit"]==OBSERVER_SOURCE
    assert execution["group"]==group and execution["original_master_status"]=="failed"
    assert execution["download"]["retrieval_is_original_artifact_data_only"] is True
    assert execution["download"]["original_workflow_reinvoked"] is False
    assert execution["download"]["artifact"]==execution["original_archive_rechecked_after_observer"]
    assert execution["download"]["artifact"]=={
        "sha256":admitted["artifact"]["artifact_sha256"],"bytes":admitted["artifact"]["artifact_bytes"]}
    assert set(execution["observer_outputs"])=={"ORIGINAL_OBSERVATION.json","ORIGINAL_COMPACT.json"}
    for filename,pin in execution["observer_outputs"].items():
        assert pin["sha256"]==report_records[filename]["sha256"] and pin["bytes"]==report_records[filename]["bytes"]
    for filename,pin in execution["preserved_record_bindings"].items():
        assert pin["sha256"]==report_records[filename]["sha256"] and pin["bytes"]==report_records[filename]["bytes"]
    findings=execution["root_admission_findings_preserved"]
    assert not findings["binding_findings"] and not findings["completed_prefix_validation_errors"]
    assert not findings["artifact_manifest_checks"]["mismatches"]
    assert observation["schema"]=="p196.continuation05.original-artifact-observation.v2"
    assert observation["status"]=="DATA_ONLY_ORIGINAL_OBSERVATION_NO_ACCEPTANCE"
    assert observation["group"]==group and observation["original_master_status"]=="failed"
    assert observation["artifact"]==admitted["artifact"]
    assert observation["runtime_controls_exact"] is True
    assert not observation["missing_controls"] and not observation["changed_controls"]
    assert observation["all624_inputs_exact"] is True and observation["inherited_pairs"]==312
    assert observation["archive_full_hash_rechecked_before_exports"] is True
    assert observation["archive_identity_before"]==observation["archive_identity_after"]
    assert not observation["binding_findings"] and not observation["completed_prefix_validation_errors"]
    assert not observation["invalid_original_json"]
    assert observation["accepted_additions_by_this_reader"]==0
    assert observation["compiler_checker_audit_helper_query_calls"]==0
    assert observation["acceptance_ledger_modified"] is False and observation["original_bytes_modified"] is False
    assert observation["root_acceptance_required"] is True
    assert observation["partial_logs_tmp_files_and_unaccepted_objects_preserved"] is True
    assert observation["original_driver_missing"] is False and observation["original_driver"]==driver
    assert len(plan["modules"])==312 and master["accepted_input_count"]==312
    assert master["status"]=="failed" and driver["returncode"]==1 and driver["gate_invocation_count"]==1
    assert driver["source_commit"]==ORIGINAL_SOURCE and driver["old_native_attempt_reinvoked"] is False
    assert driver["original_master_sha256"]==records[gp+"strict-object-verification.json"]
    assert driver["log_sha256"]==records[prefix+"driver-"+group+".log"]
    assert driver["source_plan_sha256"]==master["source_plan_sha256"]==records[cp+"plans/"+group+".json"]
    assert master["source_plan_sha256"]==primary["frozen_plan"]["sha256"]
    assert master["registry_sha256"]==plan["registry_sha256"]
    for master_key,plan_key in (("controller_sha256","controller_sha256"),
        ("strict_utility_sha256","utility_sha256"),("compiler_sha256","compiler_sha256"),
        ("checker_sha256","checker_sha256"),("checker_commit","checker_commit")):
        assert master[master_key]==plan[plan_key]
    assert master["all_preflight_inputs_verified"] is True
    assert master["all312_inputs_bound_to_root_registry"] is True
    assert master["all624_readonly_inputs_verified"] is True
    assert master["existing_modules_recompiled"] is False and master["existing_modules_replayed"] is False
    assert master["census_or_solver_invocations"]==0
    assert master["strict_limits"]==plan["strict_limits"]=={
        "cpu_seconds":1200,"wall_seconds":1210,"address_space_bytes":8589934592,
        "threads":1,"min_free_output_bytes":67108864}
    assert len(observation["inherited_source_object_files"])==624
    inherited_paths=set();seen_inputs=set()
    for binding in observation["inherited_source_object_files"]:
        name=binding["module"];kind=binding["role"]
        assert name in old and kind in ("source","object") and (name,kind) not in seen_inputs
        seen_inputs.add((name,kind))
        planned=plan["modules"][name]
        assert binding["present"] is True and binding["match"] is True
        assert binding["sha256"]==binding["expected_sha256"]==planned[kind+"_sha256"]==old[name][kind+"_sha256"]
        assert binding["bytes"]==planned[kind+"_bytes"]
        path=gp+"payload/"+planned[kind]
        inherited_paths.add(path)
        assert path not in records
        assert observation["raw_runtime_records"][path]=={"sha256":binding["sha256"],"bytes":binding["bytes"]}
    assert len(inherited_paths)==624 and len(seen_inputs)==624
    assert set(observation["raw_runtime_records"])==set(records)|inherited_paths
    for path,wanted in records.items():
        assert observation["raw_runtime_records"][path]=={"sha256":wanted,"bytes":len(cache[wanted])}
    original_manifest=original(gp+"artifact_files.json")
    assert len(original_manifest)==fixed["manifest_records"]
    for rel,wanted in original_manifest.items():
        safe(rel)
        assert observation["raw_runtime_records"][gp+rel]["sha256"]==wanted
    assert observation["artifact_manifest_checks"]=={
        "present":True,"matching_entries":fixed["manifest_records"],"mismatches":[]}
    outer=observation["original_outer_bootstrap_log"]
    assert outer["path"]=="_temp/p196-registry-continuation05-bootstrap-"+group+".log"
    assert records[outer["path"]]==outer["sha256"] and len(cache[outer["sha256"]])==outer["bytes"]
    run=json.loads(evidence_pin(cache,report_records["ORIGINAL_RUN_API.json"]))
    jobs=json.loads(evidence_pin(cache,report_records["ORIGINAL_JOBS_API.json"]))
    artifact=json.loads(evidence_pin(cache,report_records["ORIGINAL_ARTIFACT_API.json"]))
    assert run["id"]==51735868677 and run["run_attempt"]==1 and run["head_sha"]==ORIGINAL_SOURCE
    original_jobs=[j for j in jobs["jobs"] if j["id"]==admitted["artifact"]["original_job_id"]]
    assert len(original_jobs)==1 and original_jobs[0]["status"]=="completed" and original_jobs[0]["conclusion"]=="failure"
    assert artifact["id"]==admitted["artifact"]["artifact_id"]
    assert artifact["size_in_bytes"]==admitted["artifact"]["artifact_bytes"]
    assert artifact["digest"]=="sha256:"+admitted["artifact"]["artifact_sha256"]
    name=admitted["module"]
    assert master["completed_targets"]==observation["original_master_declared_prefix"]==[name]
    assert master["target_order"]==plan["target_order"] and plan["target_order"][0]==name
    assert len(observation["verified_persisted_prefix"])==1
    observed_pair=observation["verified_persisted_prefix"][0]
    assert observed_pair["module"]==name and observed_pair["endpoints"]==admitted["endpoints"]
    target=original(gp+"target-0.json")
    assert master["targets"][name]==target
    assert target["status"]=="passed" and target["stage"]=="complete"
    assert target["module"]==name and target["endpoints"]==admitted["endpoints"]
    assert records[gp+"target-0.json"]==admitted["target_receipt"]["sha256"]
    assert len(cache[records[gp+"target-0.json"]])==admitted["target_receipt"]["bytes"]
    planned=plan["targets"][name]
    assert planned["endpoints"]==admitted["endpoints"] and len(planned["endpoints"])==fixed["endpoints"]
    for kind in ("source","object"):
        wanted=admitted[kind]
        assert target[kind+"_sha256"]==wanted["sha256"]==new[name][kind+"_sha256"]
        assert observed_pair[kind+"_sha256"]==wanted["sha256"] and observed_pair[kind+"_bytes"]==wanted["bytes"]
        assert bound[kind]["sha256"]==wanted["sha256"] and bound[kind]["bytes"]==wanted["bytes"]
        path=gp+"payload/"+planned[kind]
        assert path==wanted["artifact_path"] and records[path]==wanted["sha256"]
        raw=cache[records[path]]
        assert digest(raw)==wanted["sha256"] and len(raw)==wanted["bytes"]
    assert git_blob(cache[admitted["source"]["sha256"]])==admitted["source"]["blob"]
    assert planned["source_sha256"]==admitted["source"]["sha256"]
    assert records[cp+planned["control_source"]]==admitted["source"]["sha256"]
    for flag in ("object_unchanged_after_replay","source_unchanged","object_unchanged","strict_object_and_replayed_object_identical"):
        assert target[flag] is True
    assert target["axioms"]==admitted["axioms"]==observed_pair["axioms"]==bound["axioms"]
    assert set(target["axioms"])==set(admitted["endpoints"])
    assert [s["field"] for s in admitted["stages"]]==["build","replay","endpoint_audit"]
    assert [s["field"] for s in bound["stages"]]==["build","replay","endpoint_audit"]
    absolute="/home/runner/work/"+prefix.rstrip("/")
    for field,stem in (("build","strict-build-0"),("replay","official-same-object-replay-0"),
                       ("endpoint_audit","audit-imported-endpoints-0")):
        stage=original(gp+stem+".json")
        assert stage==target[field]
        assert [a for a in master["actions"] if a.get("name")==stem]==[stage]
        assert stage["name"]==stem and stage["status"]=="passed"
        assert stage["exit_code"]==0 and stage["wall_timeout"] is False
        assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
        assert stage["address_space_limit_bytes"]==8589934592
        assert stage["cpu_affinity"]==[0] and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["cwd"]=="/home/runner/work/"+gp+"payload/sources"
        assert stage["LEAN_PATH"]=="/home/runner/work/"+gp+"payload/lib"
        assert stage["log"]=="/home/runner/work/"+gp+stem+".log"
        assert stage["log_sha256"]==records[gp+stem+".log"]
        root_stage=next(s for s in admitted["stages"] if s["field"]==field)
        primary_stage=next(s for s in bound["stages"] if s["field"]==field)
        observed_stage=next(s for s in observed_pair["stages"] if s["field"]==field)
        assert records[gp+stem+".json"]==root_stage["sha256"]==primary_stage["receipt"]["sha256"]==observed_stage["receipt"]["sha256"]
        assert len(cache[records[gp+stem+".json"]])==root_stage["bytes"]==primary_stage["receipt"]["bytes"]==observed_stage["receipt"]["bytes"]
        assert records[gp+stem+".log"]==root_stage["log_sha256"]==primary_stage["log"]["sha256"]==observed_stage["log"]["sha256"]
        assert len(cache[records[gp+stem+".log"]])==root_stage["log_bytes"]==primary_stage["log"]["bytes"]==observed_stage["log"]["bytes"]
        assert root_stage["exit_code"]==primary_stage["exit_code"]==observed_stage["exit_code"]==0
        assert stage["command"]==root_stage["command"]
        if field=="replay":
            assert stage["command"]==[absolute+"/"+plan["checker_path"],name]
        elif field=="build":
            assert stage["command"]==[absolute+"/"+plan["compiler_path"],"-j1","-DwarningAsError=true","-o",target["object"],target["source"]]
        else:
            assert stage["command"]==[absolute+"/"+plan["compiler_path"],"-j1","-DwarningAsError=true","/home/runner/work/"+gp+"AuditTarget0.lean"]
    audit_source=("import "+name+"\n"+"".join("#print axioms "+endpoint+"\n" for endpoint in admitted["endpoints"])).encode()
    assert cache[records[gp+"AuditTarget0.lean"]]==audit_source
    assert digest(audit_source)==target["audit_source_sha256"]
    for field,filename in (("build_axioms","strict-build-0.log"),("axioms","audit-imported-endpoints-0.log")):
        log=cache[records[gp+filename]].decode("utf-8")
        matches=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
        assert [m[0] for m in matches]==admitted["endpoints"]
        actual={}
        for endpoint,terms in matches:
            axioms=[term.strip() for term in terms.split(",") if term.strip()]
            assert set(axioms)<=set(("propext","Classical.choice","Quot.sound"))
            actual[endpoint]=axioms
        assert actual==target[field]==admitted["axioms"]
    assert observation["verified_endpoint_count"]==fixed["endpoints"]
    assert execution["reported_persisted_prefix_count"]==1
    assert execution["reported_endpoint_count"]==fixed["endpoints"]
    assert g["failed_or_unattempted"]==plan["target_order"][1:]
    assert set(master["targets"])==set(plan["target_order"][:2])
    failed_name=plan["target_order"][1]
    failed=original(gp+"target-1.json")
    assert failed==master["targets"][failed_name]
    assert failed["module"]==failed_name and failed["status"]=="failed" and failed["stage"]=="strict_compile"
    assert failed["source_sha256"]==plan["targets"][failed_name]["source_sha256"]
    failed_build=original(gp+"strict-build-1.json")
    assert failed_build==failed["build"]
    assert [a for a in master["actions"] if a.get("name")=="strict-build-1"]==[failed_build]
    assert failed_build["exit_code"]==fixed["failed_exit_code"]
    assert failed_build["wall_timeout"] is False
    assert failed_build["log_sha256"]==records[gp+"strict-build-1.log"]
    assert primary["failure"]["module"]==failed_name and primary["failure"]["exit_code"]==fixed["failed_exit_code"]
    assert primary["failure"]["log"]["sha256"]==records[gp+"strict-build-1.log"]
    assert "replay" not in failed and "endpoint_audit" not in failed
    assert [a["name"] for a in master["actions"]]==[
        "strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0","strict-build-1"]
    for index,unaccepted in enumerate(plan["target_order"][1:],1):
        assert gp+"payload/"+plan["targets"][unaccepted]["object"] not in records
        if index>1:
            assert gp+"target-"+str(index)+".json" not in records
    if fixed["failed_exit_code"]==-9:
        assert cache[records[gp+"strict-build-1.log"]]==b""
        assert primary["failure"]["cause"]=="UNKNOWN"
    expected_objects=sorted([p["object"] for p in plan["modules"].values()]+[planned["object"]])
    assert sorted(observation["observed_object_inventory"])==expected_objects
    assert observation["observed_object_count"]==313
    assert not observation["unaccepted_new_objects"]
    assert admitted["terminal_failed_group_preserved"] is True
    assert admitted["all_original312_pairs_match_accepted316"] is True
    assert admitted["raw_binding"]["recordCount"]==fixed["records"]
    assert admitted["raw_binding"]["controlCount"]==112
    assert admitted["raw_binding"]["allRawHashes"] is True and admitted["raw_binding"]["frozenControlExact"] is True
    assert admitted["raw_binding"]["proofInvocations"]==0
    return {name}

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify the exact316 base, add four fresh files, then verify all636."""
    assert __debug__
    destination=Path(destination).absolute()
    receipt_path=Path(receipt_path).absolute()
    assert destination.is_dir() and not destination.is_symlink()
    assert destination==destination.resolve(strict=True)
    assert not receipt_path.exists() and not receipt_path.is_symlink()
    assert receipt_path.parent.is_dir()
    assert receipt_path.parent==receipt_path.parent.resolve(strict=True)
    assert destination not in receipt_path.parents and receipt_path!=destination
    mb=read_control(manifest_path,MANIFEST_SHA);manifest=json.loads(mb)
    assert manifest["schema"]=="p196.accepted316-to318.exact-hydration-delta-manifest.v1"
    assert manifest["repository"]==REPOSITORY
    assert manifest["snapshot"]["registry"]["blob"]==CHECKPOINT_REGISTRY_BLOB
    assert manifest["snapshot"]["registry"]["sha256"]==NEW_REGISTRY_SHA
    assert manifest["snapshot"]["root_admission"]["blob"]==ROOT_ADMISSION_BLOB
    assert manifest["snapshot"]["root_admission"]["sha256"]==ROOT_ADMISSION_SHA
    assert manifest["old_registry"]["count"]==316 and manifest["old_registry"]["sha256"]==OLD_REGISTRY_SHA
    assert manifest["new_registry"]["count"]==318 and manifest["new_registry"]["sha256"]==NEW_REGISTRY_SHA
    base=manifest["base"]
    assert base["unchanged"] is True and base["raw_member_bytes"]==BASE_RAW_BYTES
    assert base["accepted_pairs"]==316 and base["members"]==632
    assert base["prior_layers_rewritten"] is False
    assert base["original299_bundle_manifest"]["sha256"]=="13fe015544347d0551a2d44fcfcee874b1351982f721227cb9c55a1e44cbd772"
    assert base["delta11_manifest"]["sha256"]=="adc297f6455ab9b2a7d727c7d86e187124d1658f3db1795c85a30c506cde74e7"
    assert base["delta2_310_312_manifest"]["sha256"]=="52dad93386493d9c1fd9f2a45add589943485fa47162c5fabb94892a9a40a734"
    assert base["delta4_312_316_manifest"]["sha256"]=="813858f4682fd87ac78f64d053f4c838b9aed7b6a5b80b012ecfc5a81f177bf3"
    oldb=read_control(old_registry_path,OLD_REGISTRY_SHA)
    newb=read_control(new_registry_path,NEW_REGISTRY_SHA)
    old,old_expected=registry_members(json.loads(oldb),316)
    new,new_expected=registry_members(json.loads(newb),318)
    assert all(new.get(name)==record for name,record in old.items())
    added=set(new)-set(old)
    assert added=={g["module"] for g in ROOT_GROUPS.values()} and len(added)==2
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==4 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert old_total==BASE_RAW_BYTES
    for rel in delta_expected:
        path=destination/safe(rel)
        assert not path.exists() and not path.is_symlink()
    bundle=manifest["bundle"]
    assert bundle["schema"]=="p196.accepted316-to318.exact-readonly-delta-bundle.v1"
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    assert bundle["added_pairs"]==2 and bundle["member_count"]==4
    assert bundle["raw_member_bytes"]==ADDED_RAW_BYTES and bundle["total_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert bundle["full_bundle_standalone_git_publication_claimed"] is False
    parts=manifest["parts"]
    assert len(parts)==3 and [p["index"] for p in parts]==[0,1,2]
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray();fetched=[]
    for pin in parts:
        raw.extend(fetch_blob(pin))
        fetched.append({key:pin[key] for key in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    assert git_blob(raw)==bundle["computed_git_blob_identity"]
    packet=json.loads(raw)
    assert packet["schema"]==bundle["schema"] and packet["snapshot"]==manifest["snapshot"]
    assert packet["base"]==base and packet["repository"]==REPOSITORY
    assert packet["added_pair_count"]==2 and packet["member_count"]==4
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES and packet["total_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert packet["proof_invocations"]==packet["accepted_proof_rebuilds"]==0
    assert packet["later_admissions_included"] is False and packet["old_bundles_changed"] is False
    assert packet["original_root_receipt_bodies_included"] is True
    assert packet["original_root_receipts_reconstructed"] is False
    assert packet["standalone_object_git_publication_claimed"] is False
    assert packet["original_full_compact_json_bytes_embedded"] is False
    assert packet["original_compact_record_bytes_preserved"] is True
    evidence=packet["evidence_records"]
    assert len(evidence)==packet["evidence_record_count"]==EVIDENCE_RECORD_COUNT
    assert manifest["evidence"]["unique_record_count"]==EVIDENCE_RECORD_COUNT
    cache={}
    for wanted,record in evidence.items():
        assert re.fullmatch(r"[0-9a-f]{64}",wanted) and record["sha256"]==wanted
        cache[wanted]=bounded_decode(record)
    assert sum(map(len,cache.values()))==packet["evidence_raw_bytes"]==EVIDENCE_RAW_BYTES
    assert manifest["evidence"]["raw_bytes"]==EVIDENCE_RAW_BYTES
    for label,body,wanted,count in (("old_registry",oldb,OLD_REGISTRY_SHA,316),("new_registry",newb,NEW_REGISTRY_SHA,318)):
        item=packet[label]
        assert item==manifest[label] and item["sha256"]==wanted and item["count"]==count
        assert evidence_pin(cache,item)==body
    admission=json.loads(evidence_pin(cache,packet["root_admission"]))
    assert packet["root_admission"]==manifest["root_admission"]
    assert packet["root_admission"]["blob"]==ROOT_ADMISSION_BLOB
    assert packet["root_admission"]["sha256"]==ROOT_ADMISSION_SHA
    assert admission["schema"]=="p196.root-original-completed-prefix-admission.v1"
    assert admission["status"]=="ROOT_ACCEPTED_EXACT_ORIGINAL05_TWO_PAIRS"
    assert admission["accepted_pairs"]==318 and admission["audited_endpoint_symbols"]==388
    assert admission["registry"]==manifest["snapshot"]["registry"]
    assert admission["previous_registry"]=={k:packet["old_registry"][k] for k in ("blob","sha256","bytes")}
    assert admission["previous_root_admission"]["sha256"]=="3335a563466e0d228fcfbb1d2b53e95f2d4f54407cd8e6a29074b0a3ad7b1481"
    assert admission["delta"]=={"source_object_pairs":2,"source_object_files":4,
        "audited_endpoint_symbols":7,"raw_additional_bytes":ADDED_RAW_BYTES,
        "raw_total_accepted_member_bytes":TOTAL_RAW_BYTES}
    assert admission["root_review"]["prior316_registry_entries_unchanged"] is True
    assert admission["root_review"]["standalone_git_object_publication_claimed"] is False
    assert admission["root_review"]["two_full_compacts_decoded_and_raw_hashed"] is True
    assert admission["root_review"]["all_six_original_stages_unique_and_bound"] is True
    assert admission["root_review"]["all_seven_printed_axioms_exact_allowed_set"] is True
    assert admission["original_proof_reinvocations"]==admission["accepted_proof_rebuilds"]==0
    assert admission["original_outcomes_changed"] is False
    assert admission["original05"]["run_id"]==51735868677 and admission["original05"]["attempt"]==1
    assert admission["original05"]["source_commit"]==ORIGINAL_SOURCE
    assert admission["original05"]["corridor_admitted"]==0
    assert admission["original05"]["thirteen_admitted"]==admission["original05"]["fourteen_one_admitted"]==1
    assert admission["original05"]["failed_or_blocked_targets_admitted"]==0
    assert admission["data_observer"]["run_id"]==51742437628
    assert admission["data_observer"]["source_commit"]==OBSERVER_SOURCE
    assert admission["data_observer"]["all_three_jobs_success"] is True
    assert admission["data_observer"]["acceptance_delta_by_observer"]==0
    assert admission["data_observer"]["no_proof_invocations"] is True
    assert admission["p196_status"]=="UNRESOLVED"
    assert packet["pairs"]==manifest["pairs"]==[new[name] for name in sorted(added)]
    assert set(packet["groups"])==set(manifest["groups"])==set(ROOT_GROUPS)
    assert {g["group"] for g in admission["groups"]}==set(ROOT_GROUPS) and len(admission["groups"])==2
    accepted=set()
    for group in ROOT_GROUPS:
        names=verify_original_group(packet,manifest,cache,group,admission,old,new)
        assert names<=added and accepted.isdisjoint(names)
        accepted.update(names)
    assert accepted==added
    files=packet["files"]
    assert len(files)==4 and set(files)==set(delta_expected)==set(manifest["member_bindings"])
    decoded={};added_total=0
    for rel,(name,kind,wanted) in sorted(delta_expected.items()):
        record=files[rel]
        assert record["module"]==name and record["kind"]==kind
        assert record["sha256"]==wanted and record["mode"]==0o444
        assert record==manifest["member_bindings"][rel]
        assert record["standalone_object_git_publication_claimed"] is False
        body=evidence_pin(cache,record)
        assert git_blob(body)==record["computed_git_blob_identity"]
        if kind=="source":
            assert git_blob(body)==record["source_blob"]
        decoded[rel]=body
        added_total+=len(body)
    assert added_total==ADDED_RAW_BYTES
    # All immutable data is checked before any delta member is created.
    for rel,body in sorted(decoded.items()):
        relative=safe(rel)
        parent=destination
        for component in relative.parts[:-1]:
            parent=parent/component
            if not parent.exists() and not parent.is_symlink():
                parent.mkdir()
            assert stat.S_ISDIR(parent.lstat().st_mode) and not parent.is_symlink()
            assert parent==parent.resolve(strict=True)
        path=destination/relative
        assert not path.exists() and not path.is_symlink()
        fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o444)
        with os.fdopen(fd,"wb") as output:
            st=os.fstat(output.fileno())
            assert stat.S_ISREG(st.st_mode) and st.st_nlink==1
            os.fchmod(output.fileno(),0o444)
            output.write(body)
        assert digest(path.read_bytes())==files[rel]["sha256"]
    members,final_identities,total=inventory(destination,new_expected)
    assert len(members)==636 and total==TOTAL_RAW_BYTES
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    result={"schema":"p196.accepted316-to318.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED318_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,"manifest_sha256":MANIFEST_SHA,
            "bundle_sha256":BUNDLE_SHA,"old_registry_sha256":OLD_REGISTRY_SHA,
            "new_registry_sha256":NEW_REGISTRY_SHA,"accepted_pairs":318,
            "added_pairs":2,"members":636,"member_bindings":members,
            "raw_member_bytes":total,"added_raw_member_bytes":added_total,
            "base_raw_member_bytes":old_total,"fetched_parts":fetched,
            "old316_bytes_modes_inodes_unchanged":True,
            "materialization":"four_fresh_readonly_files_added_to_exact_316",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_interruption_statuses_changed":False,
            "original_root_receipts_reconstructed":False,
            "later_results_included":False}
    with receipt_path.open("x") as output:
        json.dump(result,output,indent=2);output.write("\n")
    return result
