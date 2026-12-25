#!/usr/bin/env python3
"""Data-only addition of four original14 root-admitted pairs above exact335."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="cc522876b82a72bdb6930d9477e3905da05f92bf"
MANIFEST_SHA="7f9e505d3cc5a9ee7d42e1946be1c8a617bd83df41ca653bf0da455f67c77b25"
OLD_REGISTRY_SHA="3dd0f92c3e7e5ff72c85c0d003066b602f9163a76c552af46ce13f7f66feb046"
NEW_REGISTRY_SHA="687b402d61e238748bae55beae84e7c127967494714972cf5b30f64642d0c6f5"
BUNDLE_SHA="e9c887e49e00c7a64997f8e7613ea6bc0052d96c47a0a1b07d5001475a538b15"
BUNDLE_BYTES=3684974
BASE_RAW_BYTES=213937357
ADDED_RAW_BYTES=8298974
TOTAL_RAW_BYTES=222236331
EVIDENCE_RAW_BYTES=8298974
ROOT_ADMISSION_PIN={"blob":"b62e91e5f295ce05887eed4c784c918200ac396c","sha256":"ce02cbb99cf86bbe46c33c360d6173c31f0c6e8074775efcbe0c6531b197f3e7","bytes":83664}
BASE_LAYER_PINS={"manifest":{"blob":"282b8f4026cbb2f3419ac4e900cb8e2610e3cf7f","sha256":"1d0d351e4d03cd82a94ab9101bbe22ba99465168c111d7b266dd6886b5d9537b","bytes":11252},"helper":{"blob":"28c8bc1e025e0d1075c943d4714fdd609f849421","sha256":"d94cbb0412a04430c1a235de7a41336f310dfc9eb0da7e21edeefcb081a54e06","bytes":22478},"review":{"blob":"fee4388bd620fadc04212f50b5fdc64591628039","sha256":"f827547b8d2bb54180958916b50cda81160023c9bbf84002b2ce4a013724ebd6","bytes":25297}}
ORIGINAL_SOURCE="650363f250ef2ef8a2773764ac1602542fe68107"
ORIGINAL_RUN=51812035747
ORIGINAL_REPORT="34bbce9cdc9f83bcb28f8b7576121b5e37b39078"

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
             "User-Agent":"p196-exact-accepted335-to339-data-hydration"}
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
    assert admission["schema"]=="P196.Continuation14.RootOriginalAdmission339.v1"
    assert admission["status"]=="ROOT_ADMITTED_FOUR_ORIGINAL_COMPLETE_TRIPLES_TWO_FAILED_NINE_BLOCKED"
    assert admission["repository"]==REPOSITORY and admission["p196_status"]=="Actual decimal196 remains unresolved."
    assert admission["new_cap_registry"]==manifest["new_registry"]
    assert admission["current_cap_count"]==339
    assert admission["current_cap_endpoint_count"]==441
    assert admission["current_causal_count_unchanged"]==45
    assert new_registry["pairs"][:335]==old_registry["pairs"]
    assert admission["source_commit"]==ORIGINAL_SOURCE
    assert admission["source_branch"]=="research/2fda-hosted-registry-continuation14"
    assert admission["original_run_id"]==ORIGINAL_RUN and admission["original_attempt"]==1
    assert admission["original_workflow_id"]==468212603
    assert admission["terminal_report_commit"]==ORIGINAL_REPORT
    assert admission["publication_chain"][0]["commit"]==ORIGINAL_REPORT
    assert admission["publication_chain"][-1]["parent"]==ORIGINAL_SOURCE
    assert admission["check_count"]==len(admission["checks"])==120
    assert all(check["pass"] is True for check in admission["checks"])
    assert admission["original_history_unchanged"] is True
    assert admission["original_artifact_zip_downloaded"] is False
    assert admission["frozen_scope"]=={
        "accepted_inputs":334,"input_files":668,"input_raw_bytes":213341135,
        "targets":15,"printed_endpoints":44,"current_cap_registry_before":335,
        "current_causal_registry_before_and_after":45}
    jobs=admission["original_jobs"]
    assert len(jobs)==3 and all(j["status"]=="completed" for j in jobs)
    assert {j["name"]:j["conclusion"] for j in jobs}=={
        "verify (corridor)":"failure","verify (five_five)":"failure",
        "verify (diagnostic)":"success"}
    terminal=admission["group_outcomes"]
    assert terminal==manifest["original_terminal_outcomes"]
    assert [g["group"] for g in terminal]==["corridor","five_five","diagnostic"]
    assert sum(len(g["completed"]) for g in terminal)==4
    assert sum(len(g["failed"]) for g in terminal)==2
    assert sum(len(g["blocked"]) for g in terminal)==9
    assert sum(g["captured_records"] for g in terminal)==66
    assert sum(g["raw_bytes"] for g in terminal)==10703286
    primary={g["group"]:g for g in admission["original_primary_pins"]}
    assert set(primary)==set(manifest["original_complete_prefixes"])
    for group,pin in manifest["original_complete_prefixes"].items():
        assert primary[group]["complete_packet"]==pin
    raw_groups={g["group"]:g["records"] for g in admission["original_complete_raw_bindings"]}
    assert set(raw_groups)==set(primary)
    assert [len(raw_groups[g]) for g in ("corridor","five_five","diagnostic")]==[29,19,18]
    admitted=admission["accepted_pairs"]
    assert admission["new_pairs"]==len(admitted)==len(manifest["pairs"])==4
    assert admitted==manifest["pairs"] and admission["new_endpoint_prints"]==11
    names=[item["module"] for item in admitted]
    assert names==[
        "P196.NeutralNineCap.EightBulkTwoNinesClosing",
        "P196.NeutralNineCap.EightBulkTwoNinesPredecessors",
        "P196.NeutralNineCap.EightBulkFiveFivePredecessors",
        "P196.NeutralNineCap.EightBulkTwoNinesNeutralPairDiagnostic"]
    assert names==[item["module"] for item in new_registry["pairs"][335:]]
    assert [item["group"] for item in admitted]==["corridor","corridor","five_five","diagnostic"]
    assert [item["original_index"] for item in admitted]==[0,1,0,0]
    endpoint_names=[]
    for item,record in zip(admitted,new_registry["pairs"][335:]):
        assert item["original_run_id"]==ORIGINAL_RUN and item["original_attempt"]==1
        assert item["provenance"]==["original_C14_complete_strict_replay_audit"]
        assert item["module"] in next(g["completed"] for g in terminal if g["group"]==item["group"])
        raw={r["path"]:r for r in raw_groups[item["group"]]}
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            path="gate/payload/"+prefix+item["module"].replace(".","/")+extension
            member=raw[path]
            assert member["sha256"]==item[kind+"_sha256"]==record[kind+"_sha256"]
            assert member["blob"]==item[kind+"_blob"] and member["bytes"]==item[kind+"_bytes"]
            assert re.fullmatch(r"[0-9a-f]{64}",member["sha256"])
            assert re.fullmatch(r"[0-9a-f]{40}",member["blob"])
            assert 0<member["bytes"]<=ADDED_RAW_BYTES
        endpoint_names.extend(item["endpoints"])
    assert len(endpoint_names)==len(set(endpoint_names))==11
    # Reuse the immutable Root120-check admission; never reconstruct or rerun its proofs.
    return {item["module"]:item for item in admitted}

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify exact335, add eight fresh files, then verify all678 original members."""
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
    assert manifest["schema"]=="p196.accepted335-to339.exact-hydration-delta-manifest.v1"
    assert manifest["status"]=="ROOT_ADMITTED_DATA_PREPARED_HYDRATION_NOT_INVOKED"
    assert manifest["repository"]==REPOSITORY
    assert manifest["old_count"]==335 and manifest["new_count"]==339
    assert manifest["member_count"]==8 and manifest["raw_member_bytes"]==ADDED_RAW_BYTES
    assert manifest["base_raw_member_bytes"]==BASE_RAW_BYTES
    assert manifest["final_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert manifest["old_pair_records_and_order_unchanged"] is True
    assert manifest["base"]["existing_pairs"]==335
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
    assert manifest["frozen_C14_334_inputs_unchanged"] is True
    assert manifest["frozen_C15_335_inputs_unchanged"] is True
    assert manifest["current_causal45_excluded"] is True
    assert manifest["whole_standalone_blob_published"] is False
    assert manifest["record_mode"]==0o444
    original=manifest["original_run"]
    assert original["source"]==ORIGINAL_SOURCE and original["run"]==ORIGINAL_RUN
    assert original["attempt"]==1 and original["final_report"]==ORIGINAL_REPORT
    assert original["workflow_id"]==468212603
    assert original["group_statuses"]=={"corridor":"failure","five_five":"failure","diagnostic":"success"}
    assert original["complete_by_group"]=={"corridor":2,"five_five":1,"diagnostic":1}
    assert original["failed_targets"]==2 and original["blocked_targets"]==9
    assert original["original_input_pairs"]==334 and original["original_input_files"]==668
    assert original["only_completed_prefixes_admitted"] is True
    old_registry,new_registry=json.loads(oldb),json.loads(newb)
    old,old_expected=registry_members(old_registry,335)
    new,new_expected=registry_members(new_registry,339)
    assert new_registry["pairs"][:335]==old_registry["pairs"]
    assert all(new.get(name)==record for name,record in old.items())
    assert list(new)[:335]==list(old)
    added=set(new)-set(old)
    assert len(added)==4
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==8 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert len(old_identities)==670 and old_total==BASE_RAW_BYTES
    assert len({identity[:2] for identity in old_identities.values()})==670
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
    assert packet["schema"]=="p196.original14.accepted-four-pairs-portable.v1"
    assert packet["status"]=="ROOT_ADMITTED_ORIGINAL_BYTES_NO_PROOF_REEXECUTION"
    assert packet["repository"]==REPOSITORY
    assert packet["previous_registry"]==manifest["base"]["registry"]
    assert packet["successor_registry"]==manifest["new_registry"]
    assert packet["root_admission"]==ROOT_ADMISSION_PIN
    assert packet["old_count"]==335 and packet["new_count"]==339
    assert packet["additional_pairs"]==4 and packet["member_count"]==8
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["original_source"]==ORIGINAL_SOURCE
    assert packet["original_run_id"]==ORIGINAL_RUN and packet["original_attempt"]==1
    assert packet["original_report_commit"]==ORIGINAL_REPORT
    assert packet["original_complete_prefixes"]==manifest["original_complete_prefixes"]
    # The Root120 label denotes120 admission checks over66 original compact records.
    assert packet["root120_record_proof_audit_reused"] is True
    assert packet["root120_record_proof_audit_duplicated"] is False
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
    assert len(members)==len(final_identities)==678 and total==TOTAL_RAW_BYTES
    assert len({identity[:2] for identity in final_identities.values()})==678
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    result={"schema":"p196.accepted335-to339.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED339_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "old_registry_sha256":OLD_REGISTRY_SHA,"new_registry_sha256":NEW_REGISTRY_SHA,
            "root_admission":ROOT_ADMISSION_PIN,"accepted_pairs":339,"added_pairs":4,
            "members":678,"member_bindings":members,"raw_member_bytes":total,
            "added_raw_member_bytes":added_total,"base_raw_member_bytes":old_total,
            "fetched_parts":fetched,"old335_bytes_modes_inodes_unchanged":True,
            "old335_pair_records_and_prefix_order_unchanged":True,
            "root120_check_proof_audit_reused":True,
            "root66_raw_record_audit_duplicated":False,
            "portable_raw_members_validated":8,"admitted_endpoint_symbols":11,
            "original_run_id":ORIGINAL_RUN,"original_run_attempt":1,
            "original_group_statuses":original["group_statuses"],
            "original_complete_by_group":original["complete_by_group"],
            "original_failed_targets":2,"original_blocked_targets":9,
            "original_report_commit":ORIGINAL_REPORT,
            "materialization":"eight_fresh_readonly_files_added_to_exact335",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "standalone_bundle_blob_published":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_failure_statuses_changed":False,
            "original_root_receipt_reconstructed":False,"old_hydration_layers_rewritten":False,
            "failed_or_blocked_targets_included":False,"pending_repairs_included":False,
            "causal_inputs_changed":False,"current_causal45_included":False,
            "frozen_C14_334_inputs_changed":False,"frozen_C15_335_inputs_changed":False,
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
