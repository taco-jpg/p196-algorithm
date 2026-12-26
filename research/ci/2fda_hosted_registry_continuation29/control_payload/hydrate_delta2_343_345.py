#!/usr/bin/env python3
"""Data-only addition of two original16 root-admitted pairs above exact343."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="4182983c1b117775a9b300293c7d85876788b108"
MANIFEST_SHA="42e0937f2dbef400ea8a62429f705e98f053b7e53d7ef030c33e314cc126cc6c"
OLD_REGISTRY_SHA="99079d286f8fc98123dbd590d7637e86658b5686675caf39845bd552c5da0e48"
NEW_REGISTRY_SHA="76dc73a63b8f4c3cd4924648f7307c62ebc4048899a59b5db26f95df314eaea9"
BUNDLE_SHA="79e6f5447c800ae7687cd5708fcd7a962c5d4b0b095009182fefac1eefc7fca7"
BUNDLE_BYTES=616433
BASE_RAW_BYTES=230131008
ADDED_RAW_BYTES=1367525
TOTAL_RAW_BYTES=231498533
EVIDENCE_RAW_BYTES=1367525
ROOT_ADMISSION_PIN={"blob":"40be8adb04a50cc2e7d4eeb3bc281a10e679e89d","sha256":"3a6ff521f6fa327c326bede3256c7ba6fef57729995789ba1d8cf8fdfe4ab77e","bytes":44362}
BASE_LAYER_PINS={"manifest":{"blob":"d322f178882044f40398c8cb7a50237daea6462b","sha256":"b663a931bdd989892ac2b7b75169b96feecfa540c572aa7c5126cdb6e8b63041","bytes":25214},"helper":{"blob":"595db1dec3c0f189b9a38519c0519412886c2d8f","sha256":"1e58554578ebf87d942dcb5236163f4e8549cfe87d2285e1c69776cb904f6848","bytes":24728},"review":{"blob":"f2113b65f952f9da493a8383311ac52e228480a2","sha256":"8d1ea485c268415f8ee76550d12711aff44454ae55fb5f3ee8cb6400cb554c27","bytes":74422}}
ORIGINAL_SOURCE="a64001dcf321e55dfc07012f253433fec8eadae8"
ORIGINAL_RUN=51829793560
ORIGINAL_REPORT="fcfaba922fba6786f4582e96b041d0e6f594cbaf"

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
             "User-Agent":"p196-exact-accepted343-to345-data-hydration"}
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
    assert admission["schema"]=="p196.root-continuation16-original-admission.v1"
    assert admission["status"]=="ROOT_ADMITTED_EXACTLY_TWO_ORIGINAL_COMPLETE_PAIRS"
    assert admission["registry_before"]==manifest["base"]["registry"]
    assert admission["registry_after"]==manifest["new_registry"]
    assert admission["cap_pairs_before"]==343 and admission["cap_pairs_after"]==345
    assert admission["causal_pairs_unchanged"]==49
    assert admission["post_v13_modules"]==181 and admission["audited_cap_endpoint_symbols"]==454
    assert new_registry["pairs"][:343]==old_registry["pairs"]
    assert new_registry["p196_status"]=="Actual decimal196 remains unresolved."
    original=admission["original"]
    assert original==manifest["original_run"]["admission_original"]
    assert original["source_commit"]==ORIGINAL_SOURCE
    assert original["run_id"]==ORIGINAL_RUN and original["attempt"]==1
    assert original["workflow_id"]==468333570
    assert original["final_report_commit"]==ORIGINAL_REPORT
    assert original["final_report_tree"]==manifest["original_run"]["final_report_root"]
    assert original["report_path"]=="reports/research/TwoFdaRegistryContinuation16/51829793560_1"
    assert original["terminal_status"]=="completed" and original["terminal_conclusion"]=="failure"
    assert original["completed_modules"]==2 and original["completed_endpoints"]==5
    assert original["failed_modules"]==3 and original["blocked_modules"]==13
    assert admission["root_check_count"]==len(admission["root_checks"])==88
    assert admission["all_root_checks_pass"] is True
    assert all(check["pass"] is True for check in admission["root_checks"])
    evidence=manifest["root_evidence_authority"]
    assert admission["independent_check_count"]==evidence["independent_check_count"]==249
    assert evidence["root_check_count"]==88
    assert admission["independent_review"]==evidence["independent_review"]
    assert admission["independent_api_capture"]==evidence["independent_api_capture"]
    assert admission["original_report_preservation"]==evidence["original_report_preservation"]
    assert admission["original_report_preservation"]["only_original_attempt"] is True
    assert admission["qualifications"]==evidence["qualifications"]
    raw_binding=admission["raw_evidence"]
    assert raw_binding["raw_record_count"]==evidence["raw_record_count"]==43
    assert raw_binding["raw_record_bytes"]==evidence["raw_record_bytes"]==3620585
    assert raw_binding["new_source_object_members"]==4
    assert raw_binding["new_source_object_bytes"]==ADDED_RAW_BYTES
    assert raw_binding["all_raw_records_bound"] is True
    groups=raw_binding["groups"]
    assert [item["group"] for item in groups]==["corridor","structural","five_five"]
    assert [len(item["raw_records"]) for item in groups]==[29,7,7]
    assert sum(sum(record["bytes"] for record in item["raw_records"]) for item in groups)==3620585
    assert set(manifest["original_terminal_outcomes"])=={"corridor","structural","five_five"}
    assert len(admission["failed"])==3 and len(admission["blocked"])==13
    assert all(item["status"]=="failed" and item["stage"]=="strict_compile"
               for item in admission["failed"])
    assert all(item["status"]=="BLOCKED_NOT_INVOKED" for item in admission["blocked"])
    raw_groups={}
    for group in groups:
        name=group["group"]
        records=group["raw_records"]
        raw={member["path"]:member for member in records}
        assert len(raw)==len(records)
        for member in records:
            assert set(member)=={"path","blob","sha256","bytes","mode","original_encoding"}
            safe(member["path"])
            assert member["mode"]=="100644" and member["original_encoding"]=="zlib+base64"
            assert re.fullmatch(r"[0-9a-f]{40}",member["blob"])
            assert re.fullmatch(r"[0-9a-f]{64}",member["sha256"])
            assert type(member["bytes"]) is int and 0<=member["bytes"]<=3620585
        assert group["compact"]==manifest["original_complete_prefixes"][name]
        failures=[item for item in admission["failed"] if item["group"]==name]
        assert len(failures)==1
        outcome={"completed":[item["module"] for item in admission["completed_candidates"]
                              if item["group"]==name],
                 "failed_module":failures[0]["module"],
                 "blocked_targets":[item["module"] for item in admission["blocked"]
                                    if item["group"]==name],
                 "record_count":len(records),"raw_bytes":sum(item["bytes"] for item in records),
                 "compact":group["compact"],"collector_manifest":group["receipt"]}
        assert outcome==manifest["original_terminal_outcomes"][name]
        raw_groups[name]=raw
    admitted=admission["completed_candidates"]
    assert admitted==manifest["pairs"] and len(admitted)==2
    names=[item["module"] for item in admitted]
    assert names==[
        "P196.NeutralNineCap.EightBulkTwoNinesPrefixBoundary",
        "P196.NeutralNineCap.EightBulkTwoNinesTwoElevenCorridor"]
    assert names==[item["module"] for item in new_registry["pairs"][343:]]
    assert [item["group"] for item in admitted]==["corridor","corridor"]
    assert [item["index"] for item in admitted]==[0,1]
    allowed=["propext","Classical.choice","Quot.sound"]
    endpoint_names=[];bound={}
    for item,record in zip(admitted,new_registry["pairs"][343:]):
        assert item["status"]=="ROOT_ADMITTED_ORIGINAL_COMPLETE_STRICT_REPLAY_ENDPOINT_TRIPLE"
        assert record["provenance"]==["original_continuation16_strict_replay_audit"]
        raw=raw_groups[item["group"]]
        authority={"module":item["module"],"group":item["group"],"original_index":item["index"]}
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            path="gate/payload/"+prefix+item["module"].replace(".","/")+extension
            member=raw[path]
            assert member==item[kind]
            assert member["sha256"]==record[kind+"_sha256"]
            assert 0<member["bytes"]<=ADDED_RAW_BYTES
            for field in ("sha256","blob","bytes"):
                authority[kind+"_"+field]=member[field]
        assert raw[item["target_receipt"]["path"]]==item["target_receipt"]
        assert item["target_receipt"]["path"]=="gate/target-"+str(item["index"])+".json"
        expected_stages=[prefix+str(item["index"]) for prefix in
                         ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")]
        assert [stage["name"] for stage in item["stages"]]==expected_stages
        for stage in item["stages"]:
            assert type(stage["exit_code"]) is int and stage["exit_code"]==0
            assert stage["receipt"]["path"]=="gate/"+stage["name"]+".json"
            assert stage["log"]["path"]=="gate/"+stage["name"]+".log"
            assert raw[stage["receipt"]["path"]]==stage["receipt"]
            assert raw[stage["log"]["path"]]==stage["log"]
        assert set(item["axioms"])==set(item["endpoints"])
        assert all(axioms==allowed for axioms in item["axioms"].values())
        endpoint_names.extend(item["endpoints"])
        bound[item["module"]]=authority
    assert len(endpoint_names)==len(set(endpoint_names))==5
    # Reuse the immutable Root88-check admission over43 original records; no proof execution.
    return bound

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify exact343, add four fresh files, then verify all690 original members."""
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
    assert manifest["schema"]=="p196.accepted343-to345.exact-hydration-delta-manifest.v1"
    assert manifest["status"]=="ROOT_ADMITTED_DATA_PREPARED_HYDRATION_NOT_INVOKED"
    assert manifest["repository"]==REPOSITORY
    assert manifest["old_count"]==343 and manifest["new_count"]==345
    assert manifest["member_count"]==4 and manifest["raw_member_bytes"]==ADDED_RAW_BYTES
    assert manifest["base_raw_member_bytes"]==BASE_RAW_BYTES
    assert manifest["final_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert manifest["old_pair_records_and_order_unchanged"] is True
    assert manifest["base"]["existing_pairs"]==343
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
    assert manifest["frozen_C17_343_inputs_unchanged"] is True
    assert manifest["frozen_C18_339_inputs_unchanged"] is True
    assert manifest["root_admission_causal49_not_hydrated"] is True
    assert manifest["whole_standalone_blob_published"] is False
    assert manifest["record_mode"]==0o444
    original=manifest["original_run"]
    assert original["source"]==ORIGINAL_SOURCE and original["run"]==ORIGINAL_RUN
    assert original["attempt"]==1 and original["final_report"]==ORIGINAL_REPORT
    assert original["workflow_id"]==468333570
    assert original["group_statuses"]=={"corridor":"failure","structural":"failure","five_five":"failure"}
    assert original["complete_by_group"]=={"corridor":2,"structural":0,"five_five":0}
    assert original["failed_targets"]==3 and original["blocked_targets"]==13
    assert original["original_input_pairs"]==339 and original["original_input_files"]==678
    assert original["original_input_raw_bytes"]==222236331
    assert original["only_completed_prefixes_admitted"] is True
    old_registry,new_registry=json.loads(oldb),json.loads(newb)
    old,old_expected=registry_members(old_registry,343)
    new,new_expected=registry_members(new_registry,345)
    assert new_registry["pairs"][:343]==old_registry["pairs"]
    assert all(new.get(name)==record for name,record in old.items())
    assert list(new)[:343]==list(old)
    added=set(new)-set(old)
    assert len(added)==2
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==4 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert len(old_identities)==686 and old_total==BASE_RAW_BYTES
    assert len({identity[:2] for identity in old_identities.values()})==686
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
    assert len(parts)==2 and [p["index"] for p in parts]==[0,1]
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray();fetched=[]
    for part in parts:
        raw.extend(fetch_blob(part))
        fetched.append({key:part[key] for key in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    assert git_blob(raw)==bundle["blob"]
    packet=json.loads(raw)
    assert packet["schema"]=="p196.original16.accepted-two-pairs-portable.v1"
    assert packet["status"]=="ROOT_ADMITTED_ORIGINAL_BYTES_NO_PROOF_REEXECUTION"
    assert packet["repository"]==REPOSITORY
    assert packet["previous_registry"]==manifest["base"]["registry"]
    assert packet["successor_registry"]==manifest["new_registry"]
    assert packet["root_admission"]==ROOT_ADMISSION_PIN
    assert packet["old_count"]==343 and packet["new_count"]==345
    assert packet["additional_pairs"]==2 and packet["member_count"]==4
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["original_source"]==ORIGINAL_SOURCE
    assert packet["original_run_id"]==ORIGINAL_RUN and packet["original_attempt"]==1
    assert packet["original_report_commit"]==ORIGINAL_REPORT
    assert packet["original_complete_prefixes"]==manifest["original_complete_prefixes"]
    # Reuse the Root88-check admission over43 original compact records.
    assert packet["root88_check_proof_audit_reused"] is True
    assert packet["root43_raw_record_proof_audit_duplicated"] is False
    assert packet["compressed_data_strings_preserved_exactly"] is True
    assert packet["encoding_label_normalized_from"]=="zlib+base64"
    assert packet["proof_invocations"]==0 and packet["original_bytes_changed"] is False
    files=packet["files"]
    assert len(files)==4 and set(files)==set(delta_expected)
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
    assert len(members)==len(final_identities)==690 and total==TOTAL_RAW_BYTES
    assert len({identity[:2] for identity in final_identities.values()})==690
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    result={"schema":"p196.accepted343-to345.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED345_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "old_registry_sha256":OLD_REGISTRY_SHA,"new_registry_sha256":NEW_REGISTRY_SHA,
            "root_admission":ROOT_ADMISSION_PIN,"accepted_pairs":345,"added_pairs":2,
            "members":690,"member_bindings":members,"raw_member_bytes":total,
            "added_raw_member_bytes":added_total,"base_raw_member_bytes":old_total,
            "fetched_parts":fetched,"old343_bytes_modes_inodes_unchanged":True,
            "old343_pair_records_and_prefix_order_unchanged":True,
            "root88_check_proof_audit_reused":True,
            "root43_raw_record_audit_duplicated":False,
            "portable_raw_members_validated":4,"admitted_endpoint_symbols":5,
            "original_run_id":ORIGINAL_RUN,"original_run_attempt":1,
            "original_group_statuses":original["group_statuses"],
            "original_complete_by_group":original["complete_by_group"],
            "original_failed_targets":3,"original_blocked_targets":13,
            "original_report_commit":ORIGINAL_REPORT,
            "materialization":"four_fresh_readonly_files_added_to_exact343",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "standalone_bundle_blob_published":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_failure_statuses_changed":False,
            "original_root_receipt_reconstructed":False,"old_hydration_layers_rewritten":False,
            "failed_or_blocked_targets_included":False,"pending_repairs_included":False,
            "causal_inputs_changed":False,"root_admission_causal49_included":False,
            "frozen_C17_343_inputs_changed":False,"frozen_C18_339_inputs_changed":False,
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
