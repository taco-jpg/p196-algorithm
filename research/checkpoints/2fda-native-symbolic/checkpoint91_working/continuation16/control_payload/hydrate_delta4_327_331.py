#!/usr/bin/env python3
"""Data-only addition of four original11 root-admitted pairs above exact327."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="c03810d330e23600c14ebf440f203f30e8fbd4be"
MANIFEST_SHA="50160985280ad8bb9e9035cb1951e0844b5bd2e89a3d897f15c911515cc2e959"
OLD_REGISTRY_SHA="ac04f5b1ba01902eb7bc1a4aeae58df2c8c1a078f306c0a9963163590588a61b"
NEW_REGISTRY_SHA="4a07d23bb2da5725e812d29f6bf1c04e2f7dd8a1241c8ad322cd22010345cdaf"
BUNDLE_SHA="56cc73cc742d7beb7110e0f41f965f25377b126c3df4630ff4f4c6b7b994dd2b"
BUNDLE_BYTES=2445294
BASE_RAW_BYTES=199603109
ADDED_RAW_BYTES=5484618
TOTAL_RAW_BYTES=205087727
EVIDENCE_RAW_BYTES=5484618
ROOT_ADMISSION_PIN={"blob":"f70a8acb3adf27519983392e448f28f06d8acc07","sha256":"889f0017314d85d9b89c5964a003f4ae2d2bfee7de321ee259157a1911746f96","bytes":29677}
BASE_LAYER_PINS={"manifest":{"blob":"85294dede4a27fbbf6f85832d445cc5ae0606b8d","sha256":"82b9a86db830842cfdd016fc71b30ca61264a8083f2518ba2f440b081486af25","bytes":7542},"helper":{"blob":"e8a6b5b7367f127a983c7b05430f06b8f455500d","sha256":"ec9f0d3228b3b8a908f1c1d76d04633d1e862880fd136cf38ab32ccc44e9edc5","bytes":20033},"review":{"blob":"e178f0f85ededa571a381534f6a16b0d3086116d","sha256":"e9ad5d35622abc4db963c0e09fd23d11219d5c5be8c8f0578c46d8a1b945e52d","bytes":9298}}
ORIGINAL_SOURCE="9d4cc840e5e6bfdae2e3ff850ff2d2d6596e186a"
ORIGINAL_RUN=51783240929
ORIGINAL_REPORT="d223c4f1e8ccc1d443f97fbdbadead775d16d26f"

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
             "User-Agent":"p196-exact-accepted327-to331-data-hydration"}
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
    assert admission["schema"]=="p196.continuation11.root-terminal-admission.v1"
    assert admission["status"]=="PASS_FOUR_ORIGINAL_STRICT_TRIPLES_ADMITTED"
    assert admission["repository"]==REPOSITORY and admission["p196_status"]=="UNRESOLVED"
    assert admission["prior_registry"]==manifest["base"]["registry"]
    assert admission["new_registry"]==manifest["new_registry"]
    assert admission["accepted_totals"]=={
        "pairs":331,"post_v13_modules":167,"audited_endpoint_symbols":419,
        "delta_pairs":4,"delta_endpoints":9}
    assert new_registry["pairs"][:327]==old_registry["pairs"]
    assert admission["source_commit"]==ORIGINAL_SOURCE
    assert admission["original_run"]=={"id":ORIGINAL_RUN,"attempt":1}
    assert admission["report_chain"][-1]==ORIGINAL_REPORT
    assert admission["check_count"]==len(admission["checks"])==123
    assert all(check["pass"] is True for check in admission["checks"])
    assert all(value==0 for value in admission["execution_by_review"].values())
    execution=admission["original_execution"]
    assert execution["successful_compiles"]==4
    assert execution["successful_same_object_replays"]==4
    assert execution["successful_imported_audits"]==4
    assert execution["failed_targets_excluded"]==3 and execution["blocked_targets_excluded"]==42
    assert execution["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
    raw=admission["raw_evidence"]
    assert raw["records"]==67 and raw["bytes"]==7698066
    assert raw["all_source_object_receipt_SHA256_and_Git_tree_bindings_verified"] is True
    assert raw["UTF8_roundtrips_exact"] is True
    terminal=admission["terminal_outcomes"]
    original=manifest["original_run"]
    assert set(terminal)==set(original["group_statuses"])
    for group,expected in original["group_statuses"].items():
        assert terminal[group]["status"]==expected
        assert terminal[group]["complete"]==original["complete_by_group"][group]
    assert [terminal[g]["blocked"] for g in ("corridor","thirteen","fourteen_one","twelve")]==[10,5,0,27]
    assert admission["frozen_C12"]=={
        "inputs":327,"targets":14,"prints":42,"unchanged":True,
        "newly_admitted_modules_excluded_from_target_cut":True}
    admitted=admission["new_pairs"]
    assert len(admitted)==len(manifest["pairs"])==4
    assert admitted==manifest["pairs"]
    names=[item["module"] for item in admitted]
    assert len(set(names))==4 and names==[item["module"] for item in new_registry["pairs"][327:]]
    assert [item["group"] for item in admitted]==["thirteen","fourteen_one","twelve","twelve"]
    assert [item["index"] for item in admitted]==[0,0,0,1]
    endpoint_count=0
    for item,record in zip(admitted,new_registry["pairs"][327:]):
        assert item["original_run"]==ORIGINAL_RUN and item["attempt"]==1
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            member=item[kind]
            assert member["path"]=="gate/payload/"+prefix+item["module"].replace(".","/")+extension
            assert member["sha256"]==record[kind+"_sha256"]
            assert re.fullmatch(r"[0-9a-f]{64}",member["sha256"])
            assert re.fullmatch(r"[0-9a-f]{40}",member["blob"])
            assert 0<member["bytes"]<=ADDED_RAW_BYTES
        assert re.fullmatch(r"[0-9a-f]{64}",item["receipt"]["sha256"])
        assert len(set(item["endpoints"]))==len(item["endpoints"])
        assert set(item["axioms"])==set(item["endpoints"])
        assert all(set(values)<=set(("propext","Classical.choice","Quot.sound"))
                   for values in item["axioms"].values())
        endpoint_count+=len(item["endpoints"])
    assert endpoint_count==9
    # Reuse the exact original67-record admission; never reconstruct or rerun it.
    return {item["module"]:item for item in admitted}

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify exact327, add eight fresh files, then verify all662 original members."""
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
    assert manifest["schema"]=="p196.accepted327-to331.exact-hydration-delta-manifest.v1"
    assert manifest["status"]=="ROOT_ADMITTED_DATA_PREPARED_HYDRATION_NOT_INVOKED"
    assert manifest["repository"]==REPOSITORY
    assert manifest["old_count"]==327 and manifest["new_count"]==331
    assert manifest["member_count"]==8 and manifest["raw_member_bytes"]==ADDED_RAW_BYTES
    assert manifest["old_pair_records_and_order_unchanged"] is True
    assert manifest["base"]["existing_pairs"]==327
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
    assert manifest["causal44_input_packet_unchanged"] is True
    assert manifest["frozen_C12_327_inputs_unchanged"] is True
    assert manifest["whole_standalone_blob_published"] is False
    assert manifest["record_mode"]==0o444
    original=manifest["original_run"]
    assert original["source"]==ORIGINAL_SOURCE and original["run"]==ORIGINAL_RUN
    assert original["attempt"]==1 and original["final_report"]==ORIGINAL_REPORT
    assert original["group_statuses"]=={
        "corridor":"failed","thirteen":"failed","fourteen_one":"passed","twelve":"failed"}
    assert original["complete_by_group"]=={"corridor":0,"thirteen":1,"fourteen_one":1,"twelve":2}
    assert original["failed_targets"]==3 and original["blocked_targets"]==42
    assert original["only_completed_prefixes_admitted"] is True
    old_registry,new_registry=json.loads(oldb),json.loads(newb)
    old,old_expected=registry_members(old_registry,327)
    new,new_expected=registry_members(new_registry,331)
    assert new_registry["pairs"][:327]==old_registry["pairs"]
    assert all(new.get(name)==record for name,record in old.items())
    assert list(new)[:327]==list(old)
    added=set(new)-set(old)
    assert len(added)==4
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==8 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert len(old_identities)==654 and old_total==BASE_RAW_BYTES
    assert len({identity[:2] for identity in old_identities.values()})==654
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
    assert packet["schema"]=="p196.original11.accepted-four-pair-portable.v1"
    assert packet["status"]=="ROOT_ADMITTED_ORIGINAL_BYTES_NO_PROOF_REEXECUTION"
    assert packet["repository"]==REPOSITORY
    assert packet["previous_registry"]==manifest["base"]["registry"]
    assert packet["successor_registry"]==manifest["new_registry"]
    assert packet["root_admission"]==ROOT_ADMISSION_PIN
    assert packet["old_count"]==327 and packet["new_count"]==331
    assert packet["additional_pairs"]==4 and packet["member_count"]==8
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["original_source"]==ORIGINAL_SOURCE
    assert packet["original_run_id"]==ORIGINAL_RUN and packet["original_attempt"]==1
    assert packet["original_report_commit"]==ORIGINAL_REPORT
    assert packet["root67_record_proof_audit_reused"] is True
    assert packet["root67_record_proof_audit_duplicated"] is False
    assert packet["proof_invocations"]==0 and packet["original_bytes_changed"] is False
    files=packet["files"]
    assert len(files)==8 and set(files)==set(delta_expected)
    decoded={};added_total=0
    for rel,(name,kind,wanted) in sorted(delta_expected.items()):
        safe(rel)
        record=files[rel];authority=admitted[name]
        assert record["module"]==name and record["kind"]==kind
        assert record["sha256"]==wanted==authority[kind]["sha256"]
        assert record["bytes"]==authority[kind]["bytes"] and record["mode"]==0o444
        assert record["blob"]==authority[kind]["blob"]
        assert record["group"]==authority["group"] and record["index"]==authority["index"]
        assert record["original_record_path"]==authority[kind]["path"]
        body=bounded_decode(record)
        assert git_blob(body)==authority[kind]["blob"]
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
    assert len(members)==len(final_identities)==662 and total==TOTAL_RAW_BYTES
    assert len({identity[:2] for identity in final_identities.values()})==662
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    result={"schema":"p196.accepted327-to331.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED331_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "old_registry_sha256":OLD_REGISTRY_SHA,"new_registry_sha256":NEW_REGISTRY_SHA,
            "root_admission":ROOT_ADMISSION_PIN,"accepted_pairs":331,"added_pairs":4,
            "members":662,"member_bindings":members,"raw_member_bytes":total,
            "added_raw_member_bytes":added_total,"base_raw_member_bytes":old_total,
            "fetched_parts":fetched,"old327_bytes_modes_inodes_unchanged":True,
            "old327_pair_records_and_prefix_order_unchanged":True,
            "root67_raw_record_proof_audit_reused":True,
            "root67_raw_record_audit_duplicated":False,
            "portable_raw_members_validated":8,"admitted_endpoint_symbols":9,
            "original_run_id":ORIGINAL_RUN,"original_run_attempt":1,
            "original_group_statuses":original["group_statuses"],
            "original_complete_by_group":original["complete_by_group"],
            "original_failed_targets":3,"original_blocked_targets":42,
            "original_report_commit":ORIGINAL_REPORT,
            "materialization":"eight_fresh_readonly_files_added_to_exact327",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "standalone_bundle_blob_published":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_failure_statuses_changed":False,
            "original_root_receipt_reconstructed":False,"old_hydration_layers_rewritten":False,
            "failed_or_blocked_targets_included":False,"pending_repairs_included":False,
            "causal44_inputs_changed":False,"frozen_C12_327_inputs_changed":False,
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
