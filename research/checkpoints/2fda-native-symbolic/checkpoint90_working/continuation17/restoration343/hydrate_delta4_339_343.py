#!/usr/bin/env python3
"""Data-only addition of four original15 root-admitted pairs above exact339."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="b7d7ecb64b991a48c13df75a723df3965dba0890"
MANIFEST_SHA="b663a931bdd989892ac2b7b75169b96feecfa540c572aa7c5126cdb6e8b63041"
OLD_REGISTRY_SHA="687b402d61e238748bae55beae84e7c127967494714972cf5b30f64642d0c6f5"
NEW_REGISTRY_SHA="99079d286f8fc98123dbd590d7637e86658b5686675caf39845bd552c5da0e48"
BUNDLE_SHA="0575dde2946e79350ad2268aebdc37363c0368eca9075a9f9459b8439cfe6ead"
BUNDLE_BYTES=3527725
BASE_RAW_BYTES=222236331
ADDED_RAW_BYTES=7894677
TOTAL_RAW_BYTES=230131008
EVIDENCE_RAW_BYTES=7894677
ROOT_ADMISSION_PIN={"blob":"29674fe487233f0428c718062666c479a56471d0","sha256":"840edfe9778a3571837ec90b1668d6592a217cc58128b5a53286a74b193a6e8a","bytes":55582}
BASE_LAYER_PINS={"manifest":{"blob":"9e6ec6aeba49595f6e4458e9a50863ed51de3f79","sha256":"7f9e505d3cc5a9ee7d42e1946be1c8a617bd83df41ca653bf0da455f67c77b25","bytes":10619},"helper":{"blob":"a0052c4796561dbd67bd40659cfd3bba942375f3","sha256":"ba16a2cdb7a1ae2c1c0aafdf8979119da6d6f8e1da9200745e5f749adee22c75","bytes":22862},"review":{"blob":"8aef51af4b79bd497a954658c0eac017af32605c","sha256":"fe2ccc3e18991aa3b88f35bed82f0f312ef0ef864b55b97341f74e2b7be7beca","bytes":63241}}
ORIGINAL_SOURCE="e49eca641f21745218e1fb07de05b7bf9b31681c"
ORIGINAL_RUN=51822405972
ORIGINAL_REPORT="ed130364ac79327a63d0f0cb03cf166eb3ce245e"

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
             "User-Agent":"p196-exact-accepted339-to343-data-hydration"}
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

def verify_root_admission(admission,manifest,old_registry,new_registry):
    assert admission["schema"]=="p196.original-continuation15.root-admission343.v1"
    assert admission["status"]=="ROOT_ADMITTED_FOUR_ORIGINAL_COMPLETE_TRIPLES"
    assert admission["repository"]==REPOSITORY
    assert admission["p196_status"]=="Actual decimal196 remains unresolved."
    assert admission["prior_registry"]==manifest["base"]["registry"]
    assert admission["result_registry"]==manifest["new_registry"]
    assert admission["accepted_cap_before"]==339 and admission["accepted_cap_after"]==343
    assert admission["causal_count_unchanged"]==47
    assert admission["post_v13_modules"]==179 and admission["audited_cap_endpoint_symbols"]==449
    assert new_registry["pairs"][:339]==old_registry["pairs"]
    assert admission["source_commit"]==ORIGINAL_SOURCE
    assert admission["source_tree"]==manifest["original_run"]["source_tree"]
    assert admission["source_parent"]==manifest["original_run"]["source_parent"]
    assert admission["run_id"]==ORIGINAL_RUN and admission["run_attempt"]==1
    assert admission["workflow_id"]==468283783
    assert admission["original_run_conclusion"]=="failure"
    assert admission["report_commit"]==ORIGINAL_REPORT
    assert admission["report_root"]==manifest["original_run"]["final_report_root"]
    assert admission["report_commit_chain"]==[
        ORIGINAL_SOURCE,"a8ece84bb5e7e57d941b751ddcfc18b6d272542b",ORIGINAL_REPORT]
    assert admission["root_check_count"]==len(admission["root_checks"])==91
    assert all(check["pass"] is True for check in admission["root_checks"])
    assert admission["execution_by_reviewer"]=={
        "native":0,"helper":0,"Lean":0,"original_rerun":0,
        "object_rebuild":0,"artifact_archive_downloads":0}
    assert admission["failed_successors_strict_pending"] is True
    assert admission["failed_targets"]==2 and admission["blocked_targets"]==27
    raw_binding=admission["raw_binding"]
    assert raw_binding["original_compact_records"]==61
    assert raw_binding["original_compact_decoded_bytes"]==9606928
    assert raw_binding["new_source_object_files"]==8
    assert raw_binding["new_source_object_bytes"]==ADDED_RAW_BYTES
    assert raw_binding["all61_original_git_leaves_sha256_git_identity_and_bytes_verified"] is True
    assert raw_binding["standalone_binary_read_or_publication_claimed"] is False
    assert raw_binding["frozen_control_count"]==559
    terminal=admission["groups"]
    assert set(terminal)==set(manifest["original_terminal_outcomes"])=={"thirteen","twelve"}
    raw_groups={group:value["raw_bound_records"] for group,value in terminal.items()}
    assert [len(raw_groups[g]) for g in ("thirteen","twelve")]==[20,41]
    assert sum(sum(record["bytes"] for record in records) for records in raw_groups.values())==9606928
    assert sum(len(value["completed"]) for value in terminal.values())==4
    assert sum(len(value["blocked_targets"]) for value in terminal.values())==27
    assert {group:value["failed_module"] for group,value in terminal.items()}=={
        "thirteen":"P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction",
        "twelve":"P196.NeutralNineCap.EightBulkTwelveOneOpening"}
    for group,value in terminal.items():
        assert value["compact"]==manifest["original_complete_prefixes"][group]
        assert value["input_receipt_metadata_members"]==670
        assert value["input_receipt_metadata_bytes"]==213937357
        assert value["fresh_raw_old_inputs_rehashed"] is False
        outcome={"completed":value["completed"],"failed_module":value["failed_module"],
                 "blocked_targets":value["blocked_targets"],"record_count":len(raw_groups[group]),
                 "raw_bytes":sum(record["bytes"] for record in raw_groups[group]),
                 "compact":value["compact"],"collector_manifest":value["collector_manifest"]}
        assert outcome==manifest["original_terminal_outcomes"][group]
    admitted=admission["admitted_pairs"]
    assert admitted==manifest["pairs"] and len(admitted)==4
    names=[item["module"] for item in admitted]
    assert names==[
        "P196.NeutralNineCap.EightBulkThirteenTenThreePredecessors",
        "P196.NeutralNineCap.EightBulkSeventeenTwelvePredecessors",
        "P196.NeutralNineCap.EightBulkSeventeenTwelveSixthClosing",
        "P196.NeutralNineCap.EightBulkSixteenTwelvePredecessors"]
    assert names==[item["module"] for item in new_registry["pairs"][339:]]
    assert [item["group"] for item in admitted]==["thirteen","twelve","twelve","twelve"]
    assert [item["index"] for item in admitted]==[0,0,1,2]
    allowed=["propext","Classical.choice","Quot.sound"]
    assert admission["endpoint_axiom_allowlist"]==allowed
    endpoint_names=[];bound={}
    for item,record in zip(admitted,new_registry["pairs"][339:]):
        assert item["status"]=="ROOT_ADMITTED_ORIGINAL_STRICT_REPLAY_IMPORTED_AXIOM_TRIPLE"
        assert item["module"] in terminal[item["group"]]["completed"]
        assert record["provenance"]==["original_continuation15_strict_replay_audit"]
        raw={member["path"]:member for member in raw_groups[item["group"]]}
        authority={"module":item["module"],"group":item["group"],"original_index":item["index"]}
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            path="gate/payload/"+prefix+item["module"].replace(".","/")+extension
            member=raw[path]
            assert member==item[kind] and member["original_git_leaf_verified"] is True
            assert member["sha256"]==record[kind+"_sha256"]
            assert re.fullmatch(r"[0-9a-f]{64}",member["sha256"])
            assert re.fullmatch(r"[0-9a-f]{40}",member["blob"])
            assert 0<member["bytes"]<=ADDED_RAW_BYTES
            for field in ("sha256","blob","bytes"):
                authority[kind+"_"+field]=member[field]
        assert raw[item["target_receipt"]["path"]]==item["target_receipt"]
        assert item["target_receipt"]["path"]=="gate/target-"+str(item["index"])+".json"
        assert [stage["kind"] for stage in item["stages"]]==["build","replay","endpoint_audit"]
        for stage in item["stages"]:
            assert stage["exit_code"]==0
            assert raw[stage["receipt"]["path"]]==stage["receipt"]
            assert raw[stage["log"]["path"]]==stage["log"]
        assert set(item["axioms"])==set(item["endpoints"])
        assert all(axioms==allowed for axioms in item["axioms"].values())
        endpoint_names.extend(item["endpoints"])
        bound[item["module"]]=authority
    assert len(endpoint_names)==len(set(endpoint_names))==8
    # Reuse the immutable Root91-check admission over61 original records; no proof execution.
    return bound

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify exact339, add eight fresh files, then verify all686 original members."""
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
    assert manifest["schema"]=="p196.accepted339-to343.exact-hydration-delta-manifest.v1"
    assert manifest["status"]=="ROOT_ADMITTED_DATA_PREPARED_HYDRATION_NOT_INVOKED"
    assert manifest["repository"]==REPOSITORY
    assert manifest["old_count"]==339 and manifest["new_count"]==343
    assert manifest["member_count"]==8 and manifest["raw_member_bytes"]==ADDED_RAW_BYTES
    assert manifest["base_raw_member_bytes"]==BASE_RAW_BYTES
    assert manifest["final_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert manifest["old_pair_records_and_order_unchanged"] is True
    assert manifest["base"]["existing_pairs"]==339
    assert manifest["base"]["layer_manifest"]==BASE_LAYER_PINS["manifest"]
    assert manifest["base"]["layer_helper"]==BASE_LAYER_PINS["helper"]
    assert manifest["base"]["layer_review"]==BASE_LAYER_PINS["review"]
    assert manifest["base"]["registry"]=={
        "blob":git_blob(oldb),"sha256":OLD_REGISTRY_SHA,"bytes":len(oldb)}
    assert manifest["new_registry"]=={
        "blob":CHECKPOINT_REGISTRY_BLOB,"sha256":NEW_REGISTRY_SHA,"bytes":len(newb)}
    assert git_blob(newb)==CHECKPOINT_REGISTRY_BLOB
    assert manifest["root_admission"]==ROOT_ADMISSION_PIN
    assert manifest["accepted_proof_rebuilds"]==manifest["proof_invocations"]==0
    assert manifest["hydration_invoked"] is False
    assert manifest["failed_or_blocked_targets_included"] is False
    assert manifest["all_successor_repairs_excluded"] is True
    assert manifest["causal_inputs_unchanged"] is True
    assert manifest["frozen_C15_335_inputs_unchanged"] is True
    assert manifest["frozen_C16_339_inputs_unchanged"] is True
    assert manifest["root_admission_causal47_not_hydrated"] is True
    assert manifest["whole_standalone_blob_published"] is False
    assert manifest["record_mode"]==0o444
    original=manifest["original_run"]
    assert original["source"]==ORIGINAL_SOURCE and original["run"]==ORIGINAL_RUN
    assert original["attempt"]==1 and original["final_report"]==ORIGINAL_REPORT
    assert original["workflow_id"]==468283783
    assert original["group_statuses"]=={"thirteen":"failure","twelve":"failure"}
    assert original["complete_by_group"]=={"thirteen":1,"twelve":3}
    assert original["failed_targets"]==2 and original["blocked_targets"]==27
    assert original["original_input_pairs"]==335 and original["original_input_files"]==670
    assert original["original_input_raw_bytes"]==213937357
    assert original["only_completed_prefixes_admitted"] is True
    old_registry,new_registry=json.loads(oldb),json.loads(newb)
    old,old_expected=registry_members(old_registry,339)
    new,new_expected=registry_members(new_registry,343)
    assert new_registry["pairs"][:339]==old_registry["pairs"]
    assert all(new.get(name)==record for name,record in old.items())
    assert list(new)[:339]==list(old)
    added=set(new)-set(old)
    assert len(added)==4
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==8 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert len(old_identities)==678 and old_total==BASE_RAW_BYTES
    assert len({identity[:2] for identity in old_identities.values()})==678
    for rel in delta_expected:
        path=destination/safe(rel)
        assert not path.exists() and not path.is_symlink()
    admission_raw=fetch_blob(ROOT_ADMISSION_PIN)
    admission=json.loads(admission_raw)
    admitted=verify_root_admission(admission,manifest,old_registry,new_registry)
    assert set(admitted)==added
    bundle=manifest["bundle"]
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    parts=manifest["parts"]
    assert len(parts)==3 and [p["index"] for p in parts]==[0,1,2]
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray();fetched=[]
    for part in parts:
        raw.extend(fetch_blob(part))
        fetched.append({key:part[key] for key in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    assert git_blob(raw)==bundle["blob"]
    packet=json.loads(raw)
    assert packet["schema"]=="p196.original15.accepted-four-pairs-portable.v1"
    assert packet["status"]=="ROOT_ADMITTED_ORIGINAL_BYTES_NO_PROOF_REEXECUTION"
    assert packet["repository"]==REPOSITORY
    assert packet["previous_registry"]==manifest["base"]["registry"]
    assert packet["successor_registry"]==manifest["new_registry"]
    assert packet["root_admission"]==ROOT_ADMISSION_PIN
    assert packet["old_count"]==339 and packet["new_count"]==343
    assert packet["additional_pairs"]==4 and packet["member_count"]==8
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["original_source"]==ORIGINAL_SOURCE
    assert packet["original_run_id"]==ORIGINAL_RUN and packet["original_attempt"]==1
    assert packet["original_report_commit"]==ORIGINAL_REPORT
    assert packet["original_complete_prefixes"]==manifest["original_complete_prefixes"]
    # Reuse the Root91-check admission over61 original compact records.
    assert packet["root91_check_proof_audit_reused"] is True
    assert packet["root61_raw_record_proof_audit_duplicated"] is False
    assert packet["compressed_data_strings_preserved_exactly"] is True
    assert packet["encoding_label_normalized_from"]=="zlib+base64"
    assert packet["proof_invocations"]==0 and packet["original_bytes_changed"] is False
    files=packet["files"]
    assert len(files)==8 and set(files)==set(delta_expected)
    decoded={};added_total=0
    for rel,(name,kind,wanted) in sorted(delta_expected.items()):
        safe(rel)
        record=files[rel];authority=admitted[name]
        assert record["module"]==name and record["kind"]==kind
        assert record["sha256"]==wanted==authority[kind+"_sha256"]
        assert record["bytes"]==authority[kind+"_bytes"] and record["mode"]==0o444
        assert record["blob"]==authority[kind+"_blob"]
        assert record["group"]==authority["group"] and record["index"]==authority["original_index"]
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
    assert len(members)==len(final_identities)==686 and total==TOTAL_RAW_BYTES
    assert len({identity[:2] for identity in final_identities.values()})==686
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    result={"schema":"p196.accepted339-to343.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED343_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "old_registry_sha256":OLD_REGISTRY_SHA,"new_registry_sha256":NEW_REGISTRY_SHA,
            "root_admission":ROOT_ADMISSION_PIN,"accepted_pairs":343,"added_pairs":4,
            "members":686,"member_bindings":members,"raw_member_bytes":total,
            "added_raw_member_bytes":added_total,"base_raw_member_bytes":old_total,
            "fetched_parts":fetched,"old339_bytes_modes_inodes_unchanged":True,
            "old339_pair_records_and_prefix_order_unchanged":True,
            "root91_check_proof_audit_reused":True,
            "root61_raw_record_audit_duplicated":False,
            "portable_raw_members_validated":8,"admitted_endpoint_symbols":8,
            "original_run_id":ORIGINAL_RUN,"original_run_attempt":1,
            "original_group_statuses":original["group_statuses"],
            "original_complete_by_group":original["complete_by_group"],
            "original_failed_targets":2,"original_blocked_targets":27,
            "original_report_commit":ORIGINAL_REPORT,
            "materialization":"eight_fresh_readonly_files_added_to_exact339",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "standalone_bundle_blob_published":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_failure_statuses_changed":False,
            "original_root_receipt_reconstructed":False,"old_hydration_layers_rewritten":False,
            "failed_or_blocked_targets_included":False,"pending_repairs_included":False,
            "causal_inputs_changed":False,"root_admission_causal47_included":False,
            "frozen_C15_335_inputs_changed":False,"frozen_C16_339_inputs_changed":False,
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
