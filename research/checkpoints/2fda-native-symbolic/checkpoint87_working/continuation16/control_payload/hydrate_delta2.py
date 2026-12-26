#!/usr/bin/env python3
"""Data-only addition of two immutable accepted pairs to the exact310 base."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="5dceec34e2a6dfe8c65d1bfee6968e7a8706842a"
SNAPSHOT_COMMIT="8125d6d90822b246bff886630df30cf696d6af22"
MANIFEST_SHA="52dad93386493d9c1fd9f2a45add589943485fa47162c5fabb94892a9a40a734"
OLD_REGISTRY_SHA="4b215713567ff6a453aa9fee89ceba4fc0b4a62d14ca6f01305433a441bf4dbe"
NEW_REGISTRY_SHA="f1b6c7050a6fa05065826fa33c1fc193fb448b5fe2a5966ac86102204deadf47"
LEDGER_SHA="a5a395a5a3894280b5ed687e65844bc493e789f54ff029f2c06fbaf9e8dfd378"
ORIGINAL_INPUT_REGISTRY_SHA="16c06cd99f34c0bf4dc5591645c4cba196e421ce47d20e6f0eda8adf1aa855b6"
BUNDLE_SHA="f2db22e3e757886e732344cb15485646b2f0a246d6d45be2a2d8d0dac0acc12d"
BUNDLE_BYTES=3337697
BASE_RAW_BYTES=179972811
ADDED_RAW_BYTES=2712867
TOTAL_RAW_BYTES=182685678
EVIDENCE_RAW_BYTES=7621512
EVIDENCE_RECORD_COUNT=133
ROOT_RECEIPTS={
 "corridor":("72626bacb958e22e34fd8c62e3bf50b06f85b8ba","8d5fbacc62f5c165117f05af78b7965ff0f527cd5428a171f605d8ef93cbd37e",180707,2,"failed"),
 "splice":("85c01a6014263320d8a9ab7203f62ce01d889dca","3c112382f06abcc207370187f3df29db539890a00a02f1ba8750d4af287c1398",178637,4,"passed")}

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
             "User-Agent":"p196-exact-accepted310-to312-data-hydration"}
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

def verify_original_group(packet,manifest,cache,group,new):
    g=packet["groups"][group]
    assert g==manifest["groups"][group]
    pin=packet["root_acceptance_receipts"][group]
    assert pin==manifest["root_acceptance_receipts"][group]==g["original_root_receipt"]
    blob,sha,size,endpoint_count,status=ROOT_RECEIPTS[group]
    assert (pin["blob"],pin["sha256"],pin["bytes"])==(blob,sha,size)
    assert pin["body_embedded"] is True and pin["reconstructed"] is False
    receipt=json.loads(evidence_pin(cache,pin))
    assert receipt["schema"]=="p196.root-original-hosted-continuation03-acceptance.v1"
    assert receipt["status"]=="ACCEPT_COMPLETE_ORIGINAL_TRIPLES_ONLY"
    assert receipt["group"]==group and receipt["input_count"]==309
    assert receipt["input_registry_sha256"]==ORIGINAL_INPUT_REGISTRY_SHA
    assert receipt["all618_input_bytes_verified"] is True
    assert receipt["proof_tool_invocations_by_this_audit"]==0
    assert receipt["source_commit"]==g["original_source_commit"]=="48870968bd819c0d794488615f1e5e8afca78c4a"
    assert str(receipt["run_id"])==str(g["run_id"])=="51724687211"
    assert receipt["run_attempt"]==g["run_attempt"]==1
    assert receipt["original_master_status_unchanged"]==g["original_master_status"]==status
    assert receipt["new_accepted_count"]==len(receipt["accepted_pairs"])==1
    assert receipt["new_endpoint_count"]==endpoint_count
    pair=receipt["accepted_pairs"][0];a=g["accepted_pair"];name=a["module"]
    assert pair["module"]==name and name in new
    assert pair["source_sha256"]==a["source_sha256"]==new[name]["source_sha256"]
    assert pair["object_sha256"]==a["object_sha256"]==new[name]["object_sha256"]
    assert pair["receipt_sha256"]==a["target_receipt"]["sha256"]
    assert pair["endpoints"]==a["endpoints"] and len(a["endpoints"])==endpoint_count
    assert [x["stage"] for x in pair["stages"]]==["build","replay","endpoint_audit"]
    assert [x["field"] for x in a["stages"]]==["build","replay","endpoint_audit"]
    for x,y in zip(pair["stages"],a["stages"]):
        assert x["stage"]==y["field"] and x["exit_code"]==y["exit_code"]==0
        assert x["receipt_sha256"]==y["receipt"]["sha256"]
        assert x["log_sha256"]==y["log"]["sha256"]
    records=g["records"]
    assert len(records)==g["record_count"]==(125 if group=="corridor" else 106)
    for path,wanted in records.items():
        safe(path);assert wanted in cache and digest(cache[wanted])==wanted
    prefix="_temp/p196-hosted-registry-continuation03/"
    cp=prefix+"controls/"
    gp=prefix+"outputs/hosted_registry_continuation03_"+group+"_attempt01/"
    assert g["original_control_prefix"]==cp and g["original_gate_prefix"]==gp
    controls=packet["original_controls"]
    assert controls==manifest["original_controls"]
    assert controls["count"]==len(controls["files"])==87
    for rel,wanted in controls["files"].items():
        safe(rel)
        raw=cache[records[cp+rel]]
        assert len(raw)==wanted["bytes"] and digest(raw)==wanted["sha256"]
        assert git_blob(raw)==wanted["blob"]
    def original(rel):
        return json.loads(cache[records[rel]])
    plan=original(cp+"plans/"+group+".json")
    master=original(gp+"strict-object-verification.json")
    target=original(gp+"target-0.json")
    assert digest(cache[records[cp+"plans/"+group+".json"]])==receipt["plan_sha256"]
    assert records[gp+"strict-object-verification.json"]==receipt["original_master_sha256"]
    assert records[gp+"target-0.json"]==pair["receipt_sha256"]
    assert master["status"]==status and master["completed_targets"]==[name]
    assert master["targets"][name]==target
    assert master["source_plan_sha256"]==receipt["plan_sha256"]
    assert master["registry_sha256"]==ORIGINAL_INPUT_REGISTRY_SHA
    assert master["accepted_input_count"]==len(plan["modules"])==309
    assert master["all309_inputs_bound_to_root_registry"] is True
    assert master["all618_readonly_inputs_verified"] is True
    assert master["existing_modules_recompiled"] is False
    assert master["existing_modules_replayed"] is False
    assert master["census_or_solver_invocations"]==0
    assert plan["target_order"][0]==name
    planned=plan["targets"][name]
    assert planned["source_sha256"]==pair["source_sha256"]
    assert planned["endpoints"]==target["endpoints"]==pair["endpoints"]
    assert target["status"]=="passed" and target["stage"]=="complete"
    assert target["source_sha256"]==pair["source_sha256"]
    assert target["object_sha256"]==pair["object_sha256"]
    for flag in ("object_unchanged_after_replay","source_unchanged","object_unchanged","strict_object_and_replayed_object_identical"):
        assert target[flag] is True
    assert target["axioms"]==a["axioms"]
    for values in target["axioms"].values():
        assert set(values)<=set(("propext","Classical.choice","Quot.sound"))
    for kind,rel in (("source",planned["source"]),("object",planned["object"])):
        assert records[gp+"payload/"+rel]==pair[kind+"_sha256"]
        assert digest(cache[records[gp+"payload/"+rel]])==pair[kind+"_sha256"]
    for field,stem in (("build","strict-build-0"),("replay","official-same-object-replay-0"),("endpoint_audit","audit-imported-endpoints-0")):
        stage=original(gp+stem+".json")
        assert stage==target[field]
        actions=[x for x in master["actions"] if x.get("name")==stem]
        assert actions==[stage]
        assert stage["exit_code"]==0 and stage["wall_timeout"] is False
        assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
        assert stage["address_space_limit_bytes"]==8589934592
        assert len(stage["cpu_affinity"])==1 and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["log_sha256"]==records[gp+stem+".log"]
        assert digest(cache[records[gp+stem+".log"]])==stage["log_sha256"]
        bound=next(x for x in a["stages"] if x["field"]==field)
        assert records[gp+stem+".json"]==bound["receipt"]["sha256"]
    checked=receipt["checked_original_files"]
    overlap=0
    for path,wanted in checked.items():
        if path in records:
            raw=cache[records[path]]
            assert digest(raw)==wanted["sha256"] and len(raw)==wanted["bytes"]
            overlap+=1
    assert overlap==g["root_receipt_embedded_record_overlap"]==(15 if group=="corridor" else 14)
    primary=json.loads(evidence_pin(cache,g["primary"]))
    secondary=json.loads(evidence_pin(cache,g["secondary"]))
    assert primary["group"]==secondary["group"]==group
    assert primary["status"]=="PRIMARY_ORIGINAL_DATA_BINDING_PASS_ROOT_ACCEPTANCE_REQUIRED"
    assert secondary["status"]=="PASS_INDEPENDENT_ORIGINAL_PERSISTED_PREFIX_BINDING_ROOT_ACCEPTANCE_REQUIRED"
    assert primary["verified_persisted_prefix"]==[a]
    assert primary["actual_observer_process_exit_code"]==0
    assert not primary["manifest_mismatches"] and not primary["driver_and_control_findings"]
    assert not primary["completed_prefix_validation_errors"]
    assert secondary["primary"]["blob"]==g["primary"]["blob"]
    return name

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify the exact310 base, add four fresh files, then verify all624."""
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
    assert manifest["schema"]=="p196.accepted310-to312.exact-hydration-delta-manifest.v2"
    assert manifest["repository"]==REPOSITORY
    assert manifest["snapshot"]["commit"]==SNAPSHOT_COMMIT
    assert manifest["snapshot"]["registry"]["blob"]==CHECKPOINT_REGISTRY_BLOB
    assert manifest["snapshot"]["registry"]["sha256"]==NEW_REGISTRY_SHA
    assert manifest["old_registry"]["count"]==310 and manifest["old_registry"]["sha256"]==OLD_REGISTRY_SHA
    assert manifest["new_registry"]["count"]==312 and manifest["new_registry"]["sha256"]==NEW_REGISTRY_SHA
    base=manifest["base"]
    assert base["unchanged"] is True and base["raw_member_bytes"]==BASE_RAW_BYTES
    assert base["accepted_pairs"]==310 and base["members"]==620
    assert base["original299_bundle_manifest"]["sha256"]=="13fe015544347d0551a2d44fcfcee874b1351982f721227cb9c55a1e44cbd772"
    assert base["delta11_manifest"]["sha256"]=="adc297f6455ab9b2a7d727c7d86e187124d1658f3db1795c85a30c506cde74e7"
    oldb=read_control(old_registry_path,OLD_REGISTRY_SHA)
    newb=read_control(new_registry_path,NEW_REGISTRY_SHA)
    old,old_expected=registry_members(json.loads(oldb),310)
    new,new_expected=registry_members(json.loads(newb),312)
    assert all(new.get(name)==record for name,record in old.items())
    added=set(new)-set(old)
    assert len(added)==2
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==4 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert old_total==BASE_RAW_BYTES
    for rel in delta_expected:
        path=destination/safe(rel)
        assert not path.exists() and not path.is_symlink()
    bundle=manifest["bundle"]
    assert bundle["schema"]=="p196.accepted310-to312.exact-readonly-delta-bundle.v2"
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    assert bundle["added_pairs"]==2 and bundle["member_count"]==4
    assert bundle["raw_member_bytes"]==ADDED_RAW_BYTES and bundle["total_raw_member_bytes"]==TOTAL_RAW_BYTES
    parts=manifest["parts"]
    assert len(parts)==2 and [p["index"] for p in parts]==[0,1]
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray();fetched=[]
    for pin in parts:
        raw.extend(fetch_blob(pin))
        fetched.append({key:pin[key] for key in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    assert git_blob(raw)==bundle["computed_git_blob_identity"]
    packet=json.loads(raw)
    assert packet["schema"]==bundle["schema"] and packet["snapshot"]==manifest["snapshot"]
    assert packet["base"]==base
    assert packet["added_pair_count"]==2 and packet["member_count"]==4
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["total_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert packet["proof_invocations"]==packet["accepted_proof_rebuilds"]==0
    assert packet["later_gate04_results_included"] is False
    assert packet["gate04_frozen310_changed"] is False
    assert packet["original_root_receipt_bodies_included"] is True
    assert packet["original_root_receipts_reconstructed"] is False
    assert packet["prior_preparation"]==manifest["prior_preparation"]
    assert packet["prior_preparation"]["prior_bytes_unchanged"] is True
    evidence=packet["evidence_records"]
    assert len(evidence)==packet["evidence_record_count"]==EVIDENCE_RECORD_COUNT
    assert manifest["evidence"]["unique_record_count"]==EVIDENCE_RECORD_COUNT
    cache={}
    for wanted,record in evidence.items():
        assert re.fullmatch(r"[0-9a-f]{64}",wanted) and record["sha256"]==wanted
        cache[wanted]=bounded_decode(record)
    assert sum(map(len,cache.values()))==packet["evidence_raw_bytes"]==EVIDENCE_RAW_BYTES
    assert manifest["evidence"]["raw_bytes"]==EVIDENCE_RAW_BYTES
    for label,body,wanted,count in (("old_registry",oldb,OLD_REGISTRY_SHA,310),("new_registry",newb,NEW_REGISTRY_SHA,312)):
        item=packet[label]
        assert item==manifest[label] and item["sha256"]==wanted and item["count"]==count
        assert evidence_pin(cache,item)==body
    ledger=json.loads(evidence_pin(cache,packet["live_root_ledger"]))
    assert packet["live_root_ledger"]==manifest["live_root_ledger"]
    assert packet["live_root_ledger"]["sha256"]==LEDGER_SHA
    assert ledger["status"]=="ROOT_DATA_AUDITS_COMPLETED_BEFORE_HOST_OUTAGE"
    assert ledger["accepted_pairs"]==312 and ledger["registry"]["sha256"]==NEW_REGISTRY_SHA
    assert ledger["checkpoint33_snapshot_unchanged_at310"] is True
    assert ledger["original_proof_processes_reinvoked"] is False
    assert packet["pairs"]==manifest["pairs"]==[new[name] for name in sorted(added)]
    assert set(packet["groups"])==set(manifest["groups"])==set(ROOT_RECEIPTS)
    assert set(packet["root_acceptance_receipts"])==set(manifest["root_acceptance_receipts"])==set(ROOT_RECEIPTS)
    accepted=set()
    for group in ROOT_RECEIPTS:
        name=verify_original_group(packet,manifest,cache,group,new)
        assert name in added and name not in accepted
        accepted.add(name)
        prior=[x for x in ledger["groups"] if x["group"]==group]
        assert len(prior)==1 and prior[0]["root_data_audit_exit_code"]==0
        original=packet["root_acceptance_receipts"][group]
        assert prior[0]["root_data_audit_result"]["report_sha256"]==original["sha256"]
        assert prior[0]["root_data_audit_result"]["report_bytes"]==original["bytes"]
        assert prior[0]["accepted_original_pairs"]==[packet["groups"][group]["accepted_pair"]]
    assert accepted==added
    files=packet["files"]
    assert len(files)==4 and set(files)==set(delta_expected)==set(manifest["member_bindings"])
    decoded={};added_total=0
    for rel,(name,kind,wanted) in sorted(delta_expected.items()):
        record=files[rel]
        assert record["module"]==name and record["kind"]==kind
        assert record["sha256"]==wanted and record["mode"]==0o444
        assert record==manifest["member_bindings"][rel]
        body=evidence_pin(cache,record)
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
    assert len(members)==624 and total==TOTAL_RAW_BYTES
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    result={"schema":"p196.accepted310-to312.hosted-data-hydration-result.v2",
            "status":"EXACT_ACCEPTED312_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,"manifest_sha256":MANIFEST_SHA,
            "bundle_sha256":BUNDLE_SHA,"old_registry_sha256":OLD_REGISTRY_SHA,
            "new_registry_sha256":NEW_REGISTRY_SHA,"accepted_pairs":312,
            "added_pairs":2,"members":624,"member_bindings":members,
            "raw_member_bytes":total,"added_raw_member_bytes":added_total,
            "base_raw_member_bytes":old_total,"fetched_parts":fetched,
            "old310_bytes_modes_inodes_unchanged":True,
            "materialization":"four_fresh_readonly_files_added_to_exact_310",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_interruption_statuses_changed":False,
            "original_root_receipts_reconstructed":False,
            "later_results_included":False}
    with receipt_path.open("x") as output:
        json.dump(result,output,indent=2);output.write("\n")
    return result
