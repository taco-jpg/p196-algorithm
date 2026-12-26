#!/usr/bin/env python3
"""Data-only addition of one original C22 root-admitted pair above exact360."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="74f32ce69125ce749120bb99e0cf0b0be73ed530"
MANIFEST_SHA="fe1cb996e866b45e58acd20675aad34cf1152949fe2d88956633b4d8646d5f2a"
OLD_REGISTRY_SHA="34ed56cfe1812ee33bdd42a575b730ad085295a724db571bc5806d6888197d58"
NEW_REGISTRY_SHA="269f7538110215c80094f0a7e0f0e92b9d20d1e8c66b80d0e2c18c37cc7ddb70"
BUNDLE_SHA="624f0ebbc1e6e99b27f037b48a6698b2a7b622b016125909adbe287ad4f97fb3"
BUNDLE_BYTES=565904
BASE_RAW_BYTES=249570148
ADDED_RAW_BYTES=1265224
TOTAL_RAW_BYTES=250835372
EVIDENCE_RAW_BYTES=1265224
ROOT_ADMISSION_PINS=[{"id":"c22","pin":{"blob":"589275de2325c1be972f07609ad0ba87651c8a6d","sha256":"f80036cf282b1008a4ee07e5c4e5b6d34e353095e2cdec8e2b4731b6314205f1","bytes":13871}}]
BASE_LAYER_PINS={"manifest":{"blob":"95bbefe4a8d8f7b2fb197df386585f8198b7164c","sha256":"3df63895bf5cb48f3d960fa67c539d9710d8f5bdca1bc1c23486fe5825aeb138","bytes":62366},"helper":{"blob":"2d14ca062a2f7960f61e37f500c089cda04da435","sha256":"3bf6666d78769de3f99dabae1f89ed381a9e3c70c3ab63ce1609359de2710a39","bytes":26167},"review":{"blob":"757c41f36fe21e89693b3c1de1e1901766399439","sha256":"4fc8a0a2ea824b2919741ba941b58d201686e8d8b311438551cd521830ba7662","bytes":5011}}
ADMISSION_IDS=["c22"]
ADMISSION_COUNTS=[1]
ADMISSION_ROOT_CHECKS=[845]
ADMISSION_ENDPOINT_COUNTS=[1]
ADMISSION_SCHEMAS=["p196.continuation22.root-admission.v1"]
ADMISSION_STATUSES=["ACCEPT_ONE_COMPLETE_ORIGINAL_PREFIX_TRIPLE_PRESERVE_WHOLE_BATCH_FAILURE"]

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
             "User-Agent":"p196-exact-accepted360-to361-data-hydration"}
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

def control_snapshot(path,wanted):
    path=Path(path)
    before=path.lstat()
    identity=lambda s:(s.st_dev,s.st_ino,s.st_size,stat.S_IMODE(s.st_mode),
                       s.st_nlink,s.st_mtime_ns,s.st_ctime_ns)
    assert stat.S_ISREG(before.st_mode) and not path.is_symlink()
    body=read_control(path,wanted)
    after=path.lstat()
    assert identity(before)==identity(after)
    return body,identity(after)

def verify_root_admissions(admissions,manifest,old_registry,new_registry):
    assert len(admissions)==len(ROOT_ADMISSION_PINS)==1
    assert [item["id"] for item in manifest["admission_specs"]]==ADMISSION_IDS==["c22"]
    assert ADMISSION_COUNTS==[1] and ADMISSION_ENDPOINT_COUNTS==[1]
    assert new_registry["pairs"][:360]==old_registry["pairs"]
    assert new_registry["count"]==361
    assert new_registry["p196_status"]=="ACTUAL_DECIMAL196_UNRESOLVED"
    admission=admissions[0]
    spec=manifest["admission_specs"][0]
    assert spec["pin"]==ROOT_ADMISSION_PINS[0]["pin"]
    assert admission["schema"]==spec["schema"]==ADMISSION_SCHEMAS[0]
    assert admission["status"]==spec["status"]==ADMISSION_STATUSES[0]
    assert spec["registry_before_key"]=="prior_registry"
    assert spec["registry_after_key"]=="accepted_registry"
    assert admission["prior_registry"]==spec["registry_before"]==manifest["base"]["registry"]
    assert admission["accepted_registry"]==spec["registry_after"]==manifest["new_registry"]
    assert spec["old_count"]==360 and spec["new_count"]==361
    assert spec["added_pairs"]==1 and spec["added_files"]==2
    assert spec["candidate_key"]=="accepted"
    assert spec["checks_key"]=="admission_checks" and spec["check_pass_key"]=="pass"
    assert spec["check_name_key"]=="check"
    assert admission["root_check_count"]==spec["root_check_count"]==ADMISSION_ROOT_CHECKS[0]==845
    checks=admission["admission_checks"]
    assert len(checks)==spec["local_check_count"]==19
    assert all(set(check)=={"check","pass"} and type(check["check"]) is str
               and check["check"] and check["pass"] is True for check in checks)
    assert [check["check"] for check in checks]==spec["check_names"]
    assert len(set(spec["check_names"]))==19
    assert spec["independent_count_key"]=="independent_data_check_count"
    assert admission["independent_data_check_count"]==spec["independent_check_count"]==7384
    assert admission["independent_review"]==spec["independent_review"]
    for key,wanted in spec["required_fields"].items():
        assert admission[key]==wanted
    assert admission["original_terminal_status"]=="completed"
    assert admission["original_terminal_conclusion"]=="failure"
    assert admission["overall_success_claimed"] is False
    assert admission["decimal196_resolved"] is False
    assert admission["new_pairs"]==1 and admission["new_endpoint_symbols"]==1
    assert admission["new_member_bytes"]==ADDED_RAW_BYTES
    assert admission["frozen_input_registry"]==spec["original_registry"]
    assert spec["original_fixed_pairs"]==357 and spec["original_fixed_files"]==714
    assert admission["frozen_C22_unchanged"] is True
    assert admission["frozen_C23_unchanged"] is True
    assert len(admission["failed"])==spec["original_failed_count"]==2
    assert len(admission["blocked"])==spec["original_blocked_count"]==4
    pairs=manifest["pairs"]
    items=admission["accepted"]
    assert len(pairs)==len(items)==1
    assert [item["module"] for item in pairs]==[
        item["module"] for item in new_registry["pairs"][360:]]
    bound={};endpoint_names=[];subtotal=0
    allowed=["propext","Classical.choice","Quot.sound"]
    for offset,(pair,item) in enumerate(zip(pairs,items)):
        record=new_registry["pairs"][360+offset]
        name=item["module"]
        assert name==pair["module"]==record["module"] and name not in bound
        assert pair["admission_id"]=="c22" and pair["root_admission"]==spec["pin"]
        assert pair["complete_root_record"]==item and pair["registry_record"]==record
        assert pair["group"]==item["group"] and pair["index"]==item["index"]
        assert pair["original_source"]==admission["source_commit"]
        assert pair["original_run_id"]==admission["run_id"]
        assert pair["original_attempt"]==admission["attempt"]==1
        assert pair["original_fixed_pairs"]==357 and pair["original_fixed_files"]==714
        assert record["provenance"]==[spec["source_registry_provenance"]]
        assert spec["source_registry_provenance"]=="original_continuation22_strict_replay_audit"
        authority={"module":name,"admission_id":"c22","root_admission":spec["pin"],
                   "group":item["group"],"original_index":item["index"],
                   "original_input_pairs":357}
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            member=item[kind];prepared=pair[kind]
            rel=prefix+name.replace(".","/")+extension
            safe(rel)
            assert member["path"]=="gate/payload/"+rel and member["mode"]=="100644"
            assert prepared["path"]==rel and prepared["original_path"]==member["path"]
            assert prepared["original_root_member"]==member and prepared["mode"]==0o444
            assert member["sha256"]==record[kind+"_sha256"]
            assert re.fullmatch(r"[0-9a-f]{40}",member["blob"])
            assert re.fullmatch(r"[0-9a-f]{64}",member["sha256"])
            assert type(member["bytes"]) is int and 0<member["bytes"]<=ADDED_RAW_BYTES
            for field in ("blob","sha256","bytes"):
                assert prepared[field]==member[field]
                authority[kind+"_"+field]=member[field]
            subtotal+=member["bytes"]
        target=item["original_target"]
        assert target["mode"]=="100644"
        assert target["path"]==pair["original_target"]["path"]=="gate/target-"+str(item["index"])+".json"
        for field in ("blob","sha256","bytes"):
            assert target[field]==pair["original_target"][field]
        expected_names=[prefix+str(item["index"]) for prefix in
                        ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")]
        stages=pair["original_stages"]
        assert len(stages)==3 and [stage["name"] for stage in stages]==expected_names
        for stage in stages:
            original=stage["original_receipt"]
            assert type(stage["exit_code"]) is int and stage["exit_code"]==0
            assert original["name"]==stage["name"]
            assert original["status"]=="passed" and original["exit_code"]==0
            assert original["wall_timeout"] is False
            assert original["command"]==stage["original_command"]
            assert original["log_sha256"]==stage["log"]["sha256"]
            assert original["cpu_limit_seconds"]==stage["strict_limit_observation"]["cpu_limit_seconds"]==1200
            assert original["wall_limit_seconds"]==stage["strict_limit_observation"]["wall_limit_seconds"]==1210
            assert original["address_space_limit_bytes"]==stage["strict_limit_observation"]["address_space_limit_bytes"]==8589934592
            assert original["LEAN_NUM_THREADS"]==stage["strict_limit_observation"]["LEAN_NUM_THREADS"]=="1"
            assert stage["receipt"]["path"]=="gate/"+stage["name"]+".json"
            assert stage["log"]["path"]=="gate/"+stage["name"]+".log"
            for member in (stage["receipt"],stage["log"]):
                safe(member["path"])
                assert re.fullmatch(r"[0-9a-f]{40}",member["blob"])
                assert re.fullmatch(r"[0-9a-f]{64}",member["sha256"])
                assert type(member["bytes"]) is int and 0<=member["bytes"]<=ADDED_RAW_BYTES
        assert pair["endpoints"]==item["endpoints"]
        assert pair["axioms"]==item["axioms"]
        assert set(item["axioms"])==set(item["endpoints"])
        assert all(value==allowed for value in item["axioms"].values())
        assert pair["imports"]==item["imports"]
        endpoint_names.extend(item["endpoints"])
        bound[name]=authority
    assert len(bound)==1 and subtotal==spec["added_raw_member_bytes"]==ADDED_RAW_BYTES
    assert len(endpoint_names)==len(set(endpoint_names))==spec["added_endpoint_symbols"]==1
    # Reuse the immutable original C22 Root admission; no proof execution.
    return bound

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify exact360, add two fresh files, then verify all722 original members."""
    assert __debug__
    destination=Path(destination).absolute()
    receipt_path=Path(receipt_path).absolute()
    assert destination.is_dir() and not destination.is_symlink()
    assert destination==destination.resolve(strict=True)
    assert not receipt_path.exists() and not receipt_path.is_symlink()
    assert receipt_path.parent.is_dir()
    assert receipt_path.parent==receipt_path.parent.resolve(strict=True)
    assert destination not in receipt_path.parents and receipt_path!=destination
    controls=[]
    for path,wanted in ((manifest_path,MANIFEST_SHA),(old_registry_path,OLD_REGISTRY_SHA),
                        (new_registry_path,NEW_REGISTRY_SHA)):
        body,identity=control_snapshot(path,wanted)
        controls.append((Path(path),wanted,body,identity))
    mb,oldb,newb=[item[2] for item in controls]
    manifest=json.loads(mb)
    assert manifest["schema"]=="p196.accepted360-to361.exact-hydration-delta-manifest.v1"
    assert manifest["status"]=="ROOT_ADMITTED_DATA_PREPARED_HYDRATION_NOT_INVOKED"
    assert manifest["repository"]==REPOSITORY
    assert manifest["old_count"]==360 and manifest["new_count"]==361
    assert manifest["added_pairs"]==1 and manifest["member_count"]==2
    assert manifest["final_member_count"]==722 and manifest["admitted_endpoint_symbols"]==1
    assert manifest["raw_member_bytes"]==ADDED_RAW_BYTES
    assert manifest["base_raw_member_bytes"]==BASE_RAW_BYTES
    assert manifest["final_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert manifest["old_pair_records_and_order_unchanged"] is True
    assert manifest["old360_module_map_records_and_order_unchanged"] is True
    assert manifest["base"]["existing_pairs"]==360
    assert manifest["base"]["unchanged_restoration_stages"]==15
    assert manifest["base"]["layer_manifest"]==BASE_LAYER_PINS["manifest"]
    assert manifest["base"]["layer_helper"]==BASE_LAYER_PINS["helper"]
    assert manifest["base"]["layer_review"]==BASE_LAYER_PINS["review"]
    assert manifest["base"]["registry"]=={
        "blob":git_blob(oldb),"sha256":OLD_REGISTRY_SHA,"bytes":len(oldb)}
    assert manifest["new_registry"]=={
        "blob":CHECKPOINT_REGISTRY_BLOB,"sha256":NEW_REGISTRY_SHA,"bytes":len(newb)}
    assert git_blob(newb)==CHECKPOINT_REGISTRY_BLOB
    assert manifest["root_admissions"]==ROOT_ADMISSION_PINS
    assert manifest["accepted_proof_rebuilds"]==manifest["proof_invocations"]==0
    assert manifest["hydration_invoked"] is False
    assert manifest["failed_or_blocked_targets_included"] is False
    assert manifest["unaccepted_successor_repairs_included"] is False
    assert manifest["causal_inputs_unchanged"] is True
    assert manifest["frozen_C20_345_inputs_unchanged"] is True
    assert manifest["frozen_C21_345_inputs_unchanged"] is True
    assert manifest["frozen_C22_357_inputs_unchanged"] is True
    assert manifest["C22_results_consumed"] is True
    assert manifest["C22_only_one_root_admitted_original_pair_consumed"] is True
    assert manifest["frozen_C23_360_inputs_unchanged"] is True
    assert manifest["C23_results_consumed"] is False
    assert manifest["root_admission_causal49_not_hydrated"] is True
    assert manifest["all_old_hydration_helpers_and_bundles_unchanged"] is True
    assert manifest["whole_standalone_blob_published"] is False
    assert manifest["record_mode"]==0o444
    old_registry,new_registry=json.loads(oldb),json.loads(newb)
    old,old_expected=registry_members(old_registry,360)
    new,new_expected=registry_members(new_registry,361)
    assert new_registry["pairs"][:360]==old_registry["pairs"]
    assert all(new.get(name)==record for name,record in old.items())
    assert list(new)[:360]==list(old)
    added=set(new)-set(old)
    assert len(added)==1
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==2 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert len(old_identities)==720 and old_total==BASE_RAW_BYTES
    assert len({identity[:2] for identity in old_identities.values()})==720
    for rel in delta_expected:
        path=destination/safe(rel)
        assert not path.exists() and not path.is_symlink()
    admissions=[json.loads(fetch_blob(item["pin"])) for item in ROOT_ADMISSION_PINS]
    admitted=verify_root_admissions(admissions,manifest,old_registry,new_registry)
    assert set(admitted)==added
    bundle=manifest["bundle"]
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    parts=manifest["parts"]
    assert len(parts)==2 and [p["index"] for p in parts]==list(range(2))
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray();fetched=[]
    for part in parts:
        assert part["offset"]==len(raw)
        raw.extend(fetch_blob(part))
        fetched.append({key:part[key] for key in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    assert git_blob(raw)==bundle["blob"]
    packet=json.loads(raw)
    assert packet["schema"]=="p196.accepted360-to361.original-one-pair-portable.v1"
    assert packet["status"]=="ROOT_ADMITTED_ORIGINAL_BYTES_NO_PROOF_REEXECUTION"
    assert packet["repository"]==REPOSITORY
    assert packet["previous_registry"]==manifest["base"]["registry"]
    assert packet["successor_registry"]==manifest["new_registry"]
    assert packet["root_admissions"]==ROOT_ADMISSION_PINS
    assert packet["member_provenance"]==manifest["member_provenance"]
    assert packet["old_count"]==360 and packet["new_count"]==361
    assert packet["additional_pairs"]==1 and packet["member_count"]==2
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["original_groups"]==manifest["original_groups"]
    assert packet["original_root_proof_audits_reused"] is True
    assert packet["full_original_input_payload_audits_duplicated"] is False
    assert packet["compressed_data_strings_preserved_exactly"] is True
    assert packet["encoding_label_normalized_from"]=="zlib+base64"
    assert packet["standalone_member_blob_publication_claimed"] is False
    assert packet["proof_invocations"]==0 and packet["original_bytes_changed"] is False
    originals={(item["admission_id"],item["group"]):item for item in manifest["original_groups"]}
    assert len(originals)==len(manifest["original_groups"])==1
    files=packet["files"]
    assert len(files)==2 and set(files)==set(delta_expected)
    decoded={};added_total=0
    for rel,(name,kind,wanted) in sorted(delta_expected.items()):
        safe(rel)
        record=files[rel];authority=admitted[name]
        assert record["module"]==name and record["kind"]==kind
        assert record["sha256"]==wanted==authority[kind+"_sha256"]
        assert record["bytes"]==authority[kind+"_bytes"] and record["mode"]==0o444
        assert record["blob"]==authority[kind+"_blob"]
        assert record["admission_id"]==authority["admission_id"]
        assert record["root_admission"]==authority["root_admission"]
        assert record["group"]==authority["group"] and record["index"]==authority["original_index"]
        assert record["original_input_pairs"]==authority["original_input_pairs"]
        original=originals[(record["admission_id"],record["group"])]
        assert record["original_compact"]==original["compact"]
        assert record["original_input_pairs"]==original["original_input_pairs"]
        assert record["original_record_path"]=="gate/payload/"+rel
        body=bounded_decode(record)
        assert git_blob(body)==authority[kind+"_blob"]
        decoded[rel]=body
        added_total+=len(body)
    assert added_total==ADDED_RAW_BYTES
    # Recheck the exact old inventory and all controls after network/data reads.
    _,before_write_ids,before_write_total=inventory(destination,old_expected)
    assert before_write_ids==old_identities and before_write_total==BASE_RAW_BYTES
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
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
    assert len(members)==len(final_identities)==722 and total==TOTAL_RAW_BYTES
    assert len({identity[:2] for identity in final_identities.values()})==722
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    result={"schema":"p196.accepted360-to361.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED361_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "old_registry_sha256":OLD_REGISTRY_SHA,"new_registry_sha256":NEW_REGISTRY_SHA,
            "root_admissions":ROOT_ADMISSION_PINS,"accepted_pairs":361,"added_pairs":1,
            "members":722,"member_bindings":members,"raw_member_bytes":total,
            "added_raw_member_bytes":added_total,"base_raw_member_bytes":old_total,
            "fetched_parts":fetched,"old360_bytes_modes_inodes_unchanged":True,
            "old360_pair_records_and_prefix_order_unchanged":True,
            "original_root_proof_audits_reused":True,
            "full_original_input_payload_audits_duplicated":False,
            "portable_raw_members_validated":2,"admitted_endpoint_symbols":1,
            "original_groups":manifest["original_groups"],
            "original_terminal_outcomes":manifest["original_terminal_outcomes"],
            "materialization":"2_fresh_readonly_files_added_to_exact360",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "standalone_bundle_blob_published":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_failure_statuses_changed":False,
            "original_root_receipts_reconstructed":False,"old_hydration_layers_rewritten":False,
            "failed_or_blocked_targets_included":False,"pending_repairs_included":False,
            "causal_inputs_changed":False,"root_admission_causal49_included":False,
            "frozen_C20_345_inputs_changed":False,"frozen_C21_345_inputs_changed":False,
            "frozen_C22_357_inputs_changed":False,"C22_outputs_consumed":True,
            "only_root_admitted_C22_original_pair_consumed":True,
            "frozen_C23_360_inputs_changed":False,"C23_outputs_consumed":False,
            "later_results_included":False}
    receipt_raw=(json.dumps(result,indent=2)+"\n").encode("utf-8")
    fd=os.open(receipt_path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o444)
    with os.fdopen(fd,"wb") as output:
        st=os.fstat(output.fileno())
        assert stat.S_ISREG(st.st_mode) and st.st_nlink==1
        os.fchmod(output.fileno(),0o444)
        output.write(receipt_raw)
    receipt_body,receipt_identity=control_snapshot(receipt_path,digest(receipt_raw))
    assert receipt_body==receipt_raw and receipt_identity[3:5]==(0o444,1)
    # Successful return requires the post-receipt inventory and controls to remain exact.
    check_members,check_identities,check_total=inventory(destination,new_expected)
    assert check_members==members and check_identities==final_identities and check_total==total
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    return result
