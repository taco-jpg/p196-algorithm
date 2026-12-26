#!/usr/bin/env python3
"""Data-only addition of twelve original root-admitted pairs above exact345."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="9fb48631907264df2fffff071fea1f60f6116262"
MANIFEST_SHA="b8e7dd998c0c926c229e0bc2d326961c050aa5fd0f8dffe3944f7bf5ad3e426a"
OLD_REGISTRY_SHA="76dc73a63b8f4c3cd4924648f7307c62ebc4048899a59b5db26f95df314eaea9"
NEW_REGISTRY_SHA="ac91c0555aafb6ef0924de4d15316685f3d83de02a140c39871d30faf91e82b9"
BUNDLE_SHA="87428d30a1617b60cd18d1f54687e1057b34678af5547ceedd4a27ccab74dadb"
BUNDLE_BYTES=7054415
BASE_RAW_BYTES=231498533
ADDED_RAW_BYTES=15760263
TOTAL_RAW_BYTES=247258796
EVIDENCE_RAW_BYTES=15760263
ROOT_ADMISSION_PINS=[{"id":"c17","pin":{"blob":"ee114403fe72dc37944bba31ab5dfa928c965446","sha256":"2bd40ec065ab9dbff057f6bff747b41c9dda09f73acf6055e977e8d7af31c084","bytes":59579}},{"id":"c19","pin":{"blob":"e9a1769356317fb1bcf553cd2a72b6d99a9b312f","sha256":"10db2a9301b1c4f6d03acf2ae6ec60891a1e0ba776393db3ceae506b2e483c1f","bytes":16526}},{"id":"c20_repeated_ten","pin":{"blob":"5ae7c0eee27883fbc11e7ffe3a721c30e62f0cd9","sha256":"329d3a5a70789bbead724c8ad838721fb85438b6d668cc8ccaa9273d907d9d0d","bytes":10359}},{"id":"c20_prefix","pin":{"blob":"f20fec6addcd6b53790dd916dbb876f4ab67c269","sha256":"f096a9d70e4f1be33b1a02af4bfb32f86a2f0ba7ecea9f601feb995ae9b045e7","bytes":24425}}]
BASE_LAYER_PINS={"manifest":{"blob":"99d3beea684a555bf2765aa28aada1051709b6cb","sha256":"42e0937f2dbef400ea8a62429f705e98f053b7e53d7ef030c33e314cc126cc6c","bytes":19945},"helper":{"blob":"3507e67bab48221d21ad6e63407c9d7447fe3ad1","sha256":"e634307d46664d529b4e91d2e80d45554965fe32df35caf68fd76f93260f127e","bytes":25486},"review":{"blob":"bffbda7f8e53ce96bb8dcbaa8a86c13553ec809b","sha256":"3670096cbd841200653d5d387df42d392307e848d9d6564143dace3557826251","bytes":22125}}
ADMISSION_IDS=["c17","c19","c20_repeated_ten","c20_prefix"]
ADMISSION_COUNTS=[3,2,2,5]
ADMISSION_ROOT_CHECKS=[161,1188,430,519]
ADMISSION_ENDPOINT_COUNTS=[6,6,3,11]
ADMISSION_SCHEMAS=["p196.root-continuation17-original-admission.v1","p196.c19.root-original-admission.v1","p196.c20.repeated-ten.root-original-admission.v1","p196.c20.prefix.root-original-admission.v1"]
ADMISSION_STATUSES=["ROOT_ADMITTED_EXACTLY_THREE_ORIGINAL_COMPLETE_PAIRS","ADMITTED_TWO_ORIGINAL_STRICT_REPLAY_AXIOM_AUDIT_PAIRS","ADMITTED_TWO_ORIGINAL_GROUP_STRICT_REPLAY_AXIOM_AUDIT_PAIRS","ADMITTED_FIVE_ORIGINAL_PREFIX_STRICT_REPLAY_AXIOM_AUDIT_PAIRS"]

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
             "User-Agent":"p196-exact-accepted345-to357-data-hydration"}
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
    assert len(admissions)==len(ROOT_ADMISSION_PINS)==4
    assert [item["id"] for item in manifest["admission_specs"]]==ADMISSION_IDS
    assert new_registry["pairs"][:345]==old_registry["pairs"]
    assert new_registry["count"]==357
    assert new_registry["p196_status"]=="UNRESOLVED_ACTUAL_DECIMAL196"
    pairs=manifest["pairs"]
    assert len(pairs)==12
    assert [item["module"] for item in pairs]==[
        item["module"] for item in new_registry["pairs"][345:]]
    bound={};endpoint_names=[];cursor=345;pair_cursor=0
    previous=manifest["base"]["registry"]
    allowed=["propext","Classical.choice","Quot.sound"]
    for position,(spec,admission) in enumerate(zip(manifest["admission_specs"],admissions)):
        assert spec["id"]==ADMISSION_IDS[position]
        assert spec["pin"]==ROOT_ADMISSION_PINS[position]["pin"]
        assert admission["schema"]==spec["schema"]==ADMISSION_SCHEMAS[position]
        assert admission["status"]==spec["status"]==ADMISSION_STATUSES[position]
        before_key="registry_before" if position==0 else "prior_registry"
        after_key="registry_after" if position==0 else "accepted_registry"
        candidate_key="completed_candidates" if position==0 else "accepted"
        checks_key="root_checks" if position==0 else "admission_checks"
        pass_key="pass" if position==0 else "passed"
        assert spec["registry_before_key"]==before_key and spec["registry_after_key"]==after_key
        assert spec["candidate_key"]==candidate_key and spec["checks_key"]==checks_key
        assert spec["check_pass_key"]==pass_key
        assert admission[before_key]==spec["registry_before"]==previous
        assert admission[after_key]==spec["registry_after"]
        assert spec["old_count"]==cursor
        assert spec["added_pairs"]==ADMISSION_COUNTS[position]
        assert spec["new_count"]==cursor+spec["added_pairs"]
        assert spec["added_files"]==2*spec["added_pairs"]
        assert admission["root_check_count"]==spec["root_check_count"]==ADMISSION_ROOT_CHECKS[position]
        checks=admission[checks_key]
        assert len(checks)==spec["local_check_count"]
        assert all(check[pass_key] is True for check in checks)
        independent_key="independent_check_count" if position<2 else "independent_data_check_count"
        assert spec["independent_count_key"]==independent_key
        assert admission[independent_key]==spec["independent_check_count"]
        assert admission["independent_review"]==spec["independent_review"]
        for key,wanted in spec["required_fields"].items():
            assert admission[key]==wanted
        items=admission[candidate_key]
        assert len(items)==spec["added_pairs"]
        original=admission["original"] if position==0 else admission
        scope=343 if position==0 else 345
        assert spec["original_fixed_pairs"]==scope and spec["original_fixed_files"]==2*scope
        subtotal=0;group_endpoints=[]
        for item in items:
            pair=pairs[pair_cursor]
            record=new_registry["pairs"][cursor]
            name=item["module"]
            assert name==pair["module"]==record["module"] and name not in bound
            assert pair["admission_id"]==spec["id"] and pair["root_admission"]==spec["pin"]
            assert pair["complete_root_record"]==item
            assert pair["registry_record"]==record
            assert pair["group"]==item["group"] and pair["index"]==item["index"]
            assert pair["original_source"]==original["source_commit"]
            assert pair["original_run_id"]==original["run_id"]
            assert pair["original_fixed_pairs"]==scope and pair["original_fixed_files"]==2*scope
            assert pair["original_attempt"]==original["attempt"]==1
            provenance=("original_continuation17_strict_replay_audit" if position==0 else
                        "original_continuation19_strict_replay_audit" if position==1 else
                        "original_continuation20_repeated_ten_strict_replay_audit" if position==2 else
                        "original_continuation20_prefix_strict_replay_audit")
            assert record["provenance"]==[provenance]
            authority={"module":name,"admission_id":spec["id"],"root_admission":spec["pin"],
                       "group":item["group"],"original_index":item["index"],
                       "original_input_pairs":scope}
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
            target_key="target_receipt" if position==0 else "original_target"
            target=item[target_key]
            assert target["path"]==pair["original_target"]["path"]=="gate/target-"+str(item["index"])+".json"
            for field in ("blob","sha256","bytes"):
                assert target[field]==pair["original_target"][field]
            expected_names=[prefix+str(item["index"]) for prefix in
                            ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")]
            stages=pair["original_stages"]
            assert len(stages)==3 and [stage["name"] for stage in stages]==expected_names
            for stage in stages:
                assert type(stage["exit_code"]) is int and stage["exit_code"]==0
                assert stage["receipt"]["path"]=="gate/"+stage["name"]+".json"
                assert stage["log"]["path"]=="gate/"+stage["name"]+".log"
                for member in (stage["receipt"],stage["log"]):
                    safe(member["path"])
                    assert re.fullmatch(r"[0-9a-f]{40}",member["blob"])
                    assert re.fullmatch(r"[0-9a-f]{64}",member["sha256"])
                    assert type(member["bytes"]) is int and 0<=member["bytes"]<=ADDED_RAW_BYTES
            if position==0:
                assert [stage["name"] for stage in item["stages"]]==expected_names
                for original_stage,stage in zip(item["stages"],stages):
                    assert original_stage["exit_code"]==stage["exit_code"]==0
                    for kind in ("receipt","log"):
                        for field in ("path","blob","sha256","bytes"):
                            assert original_stage[kind][field]==stage[kind][field]
            assert pair["endpoints"]==item["endpoints"]
            assert pair["axioms"]==item["axioms"]
            assert set(item["axioms"])==set(item["endpoints"])
            assert all(value==allowed for value in item["axioms"].values())
            imports_key="source_imports" if position==0 else "imports"
            assert pair["imports"]==item[imports_key]
            group_endpoints.extend(item["endpoints"])
            bound[name]=authority
            cursor+=1;pair_cursor+=1
        assert subtotal==spec["added_raw_member_bytes"]
        assert len(group_endpoints)==spec["added_endpoint_symbols"]==ADMISSION_ENDPOINT_COUNTS[position]
        endpoint_names.extend(group_endpoints)
        previous=admission[after_key]
    assert cursor==357 and pair_cursor==12 and len(bound)==12
    assert previous==manifest["new_registry"]
    assert len(endpoint_names)==len(set(endpoint_names))==26
    assert sum(spec["added_raw_member_bytes"] for spec in manifest["admission_specs"])==ADDED_RAW_BYTES
    # Reuse the four immutable original Root admissions; no proof execution.
    return bound

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify exact345, add twenty-four fresh files, then verify all714 original members."""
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
    assert manifest["schema"]=="p196.accepted345-to357.exact-hydration-delta-manifest.v1"
    assert manifest["status"]=="ROOT_ADMITTED_DATA_PREPARED_HYDRATION_NOT_INVOKED"
    assert manifest["repository"]==REPOSITORY
    assert manifest["old_count"]==345 and manifest["new_count"]==357
    assert manifest["added_pairs"]==12 and manifest["member_count"]==24
    assert manifest["final_member_count"]==714 and manifest["admitted_endpoint_symbols"]==26
    assert manifest["raw_member_bytes"]==ADDED_RAW_BYTES
    assert manifest["base_raw_member_bytes"]==BASE_RAW_BYTES
    assert manifest["final_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert manifest["old_pair_records_and_order_unchanged"] is True
    assert manifest["old345_module_map_records_and_order_unchanged"] is True
    assert manifest["base"]["existing_pairs"]==345
    assert manifest["base"]["unchanged_restoration_stages"]==13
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
    assert manifest["C21_results_consumed"] is False
    assert manifest["root_admission_causal49_not_hydrated"] is True
    assert manifest["all_old_hydration_helpers_and_bundles_unchanged"] is True
    assert manifest["whole_standalone_blob_published"] is False
    assert manifest["record_mode"]==0o444
    old_registry,new_registry=json.loads(oldb),json.loads(newb)
    old,old_expected=registry_members(old_registry,345)
    new,new_expected=registry_members(new_registry,357)
    assert new_registry["pairs"][:345]==old_registry["pairs"]
    assert all(new.get(name)==record for name,record in old.items())
    assert list(new)[:345]==list(old)
    added=set(new)-set(old)
    assert len(added)==12
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==24 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert len(old_identities)==690 and old_total==BASE_RAW_BYTES
    assert len({identity[:2] for identity in old_identities.values()})==690
    for rel in delta_expected:
        path=destination/safe(rel)
        assert not path.exists() and not path.is_symlink()
    admissions=[json.loads(fetch_blob(item["pin"])) for item in ROOT_ADMISSION_PINS]
    admitted=verify_root_admissions(admissions,manifest,old_registry,new_registry)
    assert set(admitted)==added
    bundle=manifest["bundle"]
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    parts=manifest["parts"]
    assert len(parts)==6 and [p["index"] for p in parts]==list(range(6))
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray();fetched=[]
    for part in parts:
        assert part["offset"]==len(raw)
        raw.extend(fetch_blob(part))
        fetched.append({key:part[key] for key in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    assert git_blob(raw)==bundle["blob"]
    packet=json.loads(raw)
    assert packet["schema"]=="p196.accepted345-to357.original-twelve-pairs-portable.v1"
    assert packet["status"]=="ROOT_ADMITTED_ORIGINAL_BYTES_NO_PROOF_REEXECUTION"
    assert packet["repository"]==REPOSITORY
    assert packet["previous_registry"]==manifest["base"]["registry"]
    assert packet["successor_registry"]==manifest["new_registry"]
    assert packet["root_admissions"]==ROOT_ADMISSION_PINS
    assert packet["member_provenance"]==manifest["member_provenance"]
    assert packet["old_count"]==345 and packet["new_count"]==357
    assert packet["additional_pairs"]==12 and packet["member_count"]==24
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["original_groups"]==manifest["original_groups"]
    assert packet["original_root_proof_audits_reused"] is True
    assert packet["full_original_input_payload_audits_duplicated"] is False
    assert packet["compressed_data_strings_preserved_exactly"] is True
    assert packet["encoding_label_normalized_from"]=="zlib+base64"
    assert packet["standalone_member_blob_publication_claimed"] is False
    assert packet["proof_invocations"]==0 and packet["original_bytes_changed"] is False
    originals={(item["admission_id"],item["group"]):item for item in manifest["original_groups"]}
    assert len(originals)==len(manifest["original_groups"])==6
    files=packet["files"]
    assert len(files)==24 and set(files)==set(delta_expected)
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
    assert len(members)==len(final_identities)==714 and total==TOTAL_RAW_BYTES
    assert len({identity[:2] for identity in final_identities.values()})==714
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    result={"schema":"p196.accepted345-to357.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED357_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "old_registry_sha256":OLD_REGISTRY_SHA,"new_registry_sha256":NEW_REGISTRY_SHA,
            "root_admissions":ROOT_ADMISSION_PINS,"accepted_pairs":357,"added_pairs":12,
            "members":714,"member_bindings":members,"raw_member_bytes":total,
            "added_raw_member_bytes":added_total,"base_raw_member_bytes":old_total,
            "fetched_parts":fetched,"old345_bytes_modes_inodes_unchanged":True,
            "old345_pair_records_and_prefix_order_unchanged":True,
            "original_root_proof_audits_reused":True,
            "full_original_input_payload_audits_duplicated":False,
            "portable_raw_members_validated":24,"admitted_endpoint_symbols":26,
            "original_groups":manifest["original_groups"],
            "original_terminal_outcomes":manifest["original_terminal_outcomes"],
            "materialization":"24_fresh_readonly_files_added_to_exact345",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "standalone_bundle_blob_published":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_failure_statuses_changed":False,
            "original_root_receipts_reconstructed":False,"old_hydration_layers_rewritten":False,
            "failed_or_blocked_targets_included":False,"pending_repairs_included":False,
            "causal_inputs_changed":False,"root_admission_causal49_included":False,
            "frozen_C20_345_inputs_changed":False,"frozen_C21_345_inputs_changed":False,
            "C21_outputs_consumed":False,"later_results_included":False}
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
