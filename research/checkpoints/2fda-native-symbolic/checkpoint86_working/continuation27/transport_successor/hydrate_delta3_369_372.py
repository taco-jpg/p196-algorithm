"""Data-only addition of three original C25 root-admitted pairs above exact369."""
import base64, hashlib, json, os, re, stat, urllib.request, zlib
from pathlib import Path, PurePosixPath

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="2ded960b930a96a6e796ff0494e5e6f1d36a3297"
MANIFEST_SHA="1b0aadeab586f3853069813c0f0892e1c3e9072d0db7cb5006ddf87e6fee0ae5"
ACCEPTED299_TRANSPORT_PINS={"baseline":{"blob":"33a9a609e0a707d7508f2505ffc7d74285e14ed3","sha256":"35d4686ac52983eee24115533f23ce8018ca31bd969fb51ae509003f7ab931cb","bytes":6611},"successor":{"blob":"e76b9a751db9e03c9b3827826b6d12f2fe62c556","sha256":"5e1fc6960d5813914fc7dab029eb752b75a07a6aab4effddd3d6ece2722ba37b","bytes":14389}}
OLD_REGISTRY_SHA="0d683e0d0f7d25f30d304e3a65dca8c06cfac9ba67ebe8c2569c0429c2eaf4df"
NEW_REGISTRY_SHA="ac85e45e4d685675edf2c47642eab8d10f056fb50d83a2922c5c9e1b08fd53ec"
BUNDLE_SHA="601d0c5cb52b4ffac9c53648de5933314e8cf8f9c591a2073bdd416aee6dc2c8"
BUNDLE_BYTES=1986594
BASE_RAW_BYTES=257212397
ADDED_RAW_BYTES=4427681
TOTAL_RAW_BYTES=261640078
EVIDENCE_RAW_BYTES=4427681
ROOT_ADMISSION_PINS=[{"id":"c25_five_five","pin":{"blob":"425561ac220038e97a21bfb4a8f3d55796f918c8","sha256":"da08a9db4c47c65ca69250df77976c56a153ef26f3c0c29eb0268c3f4587b9ed","bytes":10841}},{"id":"c25_phase17","pin":{"blob":"e446f8d0f8bf04710a14bb371c6e78c423831d11","sha256":"7f488abb7bd5b02534736e94348707c3aa7fefc4d81887c34007d473ce220728","bytes":6038}}]
BASE_LAYER_PINS={"manifest":{"blob":"82abee273b8d206c414b95209b62546e88933c29","sha256":"5f4677ab301dae2282c820fe39ff8b82ac8d244966a6448bade472ac01af844f","bytes":149062},"helper":{"blob":"cc2c85206672748d6fe701ca4f1e2a936717efc2","sha256":"95675195568e8f74c83d22b5bb66d627e131cce1dd8ea2676869dc78a2adcdba","bytes":31490},"review":{"blob":"a45b0f543a78b47ebd8bad677f044a24346fcb73","sha256":"7b51496decea1694f5c83653e8e1773cd7c54186d2b6705d981e95c850299cfd","bytes":8392}}
ADMISSION_IDS=["c25_five_five","c25_phase17"]
ADMISSION_COUNTS=[2,1]
ADMISSION_ROOT_CHECKS=[1969,1902]
ADMISSION_ENDPOINT_COUNTS=[5,1]
ADMISSION_SCHEMAS=["P196_ROOT_C25_ORIGINAL_FIVE_FIVE_ADMISSION_V1","P196_ROOT_C25_ORIGINAL_PHASE17_ADMISSION_V1"]
ADMISSION_STATUSES=["ROOT_ACCEPTED_TWO_ORIGINAL_STRICT_REPLAY_IMPORTED_AXIOM_AUDIT_PAIRS","ROOT_ACCEPTED_ORIGINAL_STRICT_REPLAY_IMPORTED_AXIOM_AUDIT_PAIR"]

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
             "User-Agent":"p196-exact-accepted369-to372-data-hydration"}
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
    assert len(admissions)==len(ROOT_ADMISSION_PINS)==2
    specs=manifest["admission_specs"]
    assert len(specs)==2 and [item["id"] for item in specs]==ADMISSION_IDS==["c25_five_five","c25_phase17"]
    assert ADMISSION_COUNTS==[2,1] and ADMISSION_ENDPOINT_COUNTS==[5,1]
    assert ADMISSION_ROOT_CHECKS==[1969,1902]
    assert new_registry["pairs"][:369]==old_registry["pairs"]
    assert new_registry["count"]==372
    assert new_registry["p196_status"]=="UNRESOLVED_ACTUAL_DECIMAL196"
    assert new_registry["schema"]=="p196.accepted-cap372.registry.v1"
    pairs=manifest["pairs"]
    assert len(pairs)==3
    assert [pair["module"] for pair in pairs]==[
        item["module"] for item in new_registry["pairs"][369:]]
    previous_pin=manifest["base"]["registry"]
    offset=369;pair_offset=0;bound={};endpoint_names=[];total=0
    allowed=["propext","Classical.choice","Quot.sound"]
    for j,(admission,spec) in enumerate(zip(admissions,specs)):
        admission_id=ADMISSION_IDS[j]
        group=("five_five","phase17_reset")[j]
        assert spec["id"]==admission_id and spec["pin"]==ROOT_ADMISSION_PINS[j]["pin"]
        assert sorted(admission)==spec["root_admission_keys"]
        assert admission["schema"]==spec["schema"]==ADMISSION_SCHEMAS[j]
        assert admission["status"]==spec["status"]==ADMISSION_STATUSES[j]
        assert spec["registry_before_key"]=="prior_registry"
        assert spec["registry_after_key"]=="updated_registry"
        assert admission["prior_registry"]==spec["registry_before"]==previous_pin
        expected_after=(manifest["intermediate371_registry"],manifest["new_registry"])[j]
        assert admission["updated_registry"]==spec["registry_after"]==expected_after
        count=ADMISSION_COUNTS[j]
        assert spec["old_count"]==offset and spec["new_count"]==offset+count
        assert spec["added_pairs"]==count and spec["added_files"]==2*count
        assert spec["candidate_key"]=="admitted" and spec["target_key"]=="target"
        assert spec["checks_representation"]=="INTEGER_COUNTS_AND_PINNED_EXTERNAL_AUDIT_NO_INLINE_CHECK_RECORDS"
        assert "admission_checks" not in admission
        assert admission["root_raw_checks"]==spec["root_raw_checks"]==(125,81)[j]
        assert admission["root_admission_checks"]==spec["root_admission_checks"]==(1844,1821)[j]
        assert admission["root_total_checks"]==spec["root_check_count"]==ADMISSION_ROOT_CHECKS[j]
        assert admission["root_total_checks"]==admission["root_raw_checks"]+admission["root_admission_checks"]
        assert admission["root_admission_audit"]==spec["root_admission_audit"]
        assert admission["root_raw_evidence"]==spec["root_original_authority"]
        assert admission["independent_checks"]==spec["independent_check_count"]==(1910,1862)[j]
        assert admission["independent_original_review"]==spec["independent_review"]
        assert admission["all_checks_pass"] is True
        assert set(spec["required_fields"])==set(admission)-{"admitted"}
        for key,wanted in spec["required_fields"].items():
            assert admission[key]==wanted
        assert admission["prior_records_and_order_preserved"] is True
        assert admission["whole_run_success_claimed"] is False
        assert admission["old728_raw_physical_rehash_claimed"] is False
        assert admission["legacy_receipt_labels_qualified"] is True
        if j==0:
            assert admission["whole_group_success_claimed"] is False
            assert admission["other_C25_groups_admitted"] is False
            assert admission["raw_new_objects_freshly_recomputed"] is True
            assert len(admission["blocked_original"])==6
            assert admission["failed_original"]["module"]=="P196.NeutralNineCap.EightBulkTwelveThreeFivesExclusion"
            assert admission["failed_original"]["exit_code"]==-9
            assert admission["failed_original"]["wall_timeout"] is False
            assert type(admission["failed_master_qualification"]) is str and admission["failed_master_qualification"]
        else:
            assert admission["whole_original_group_success"] is True
            assert admission["other_new_C25_groups_admitted"] is False
            assert admission["raw_new_object_freshly_recomputed"] is True
            assert admission["original_postflight_all_input_bytes_unchanged_present"] is True
            assert admission["original_postflight_same_object_identity_present"] is True
            assert admission["prior_five_five_report_subtree_preserved"] is True
            assert admission["all_C25_original_pairs_admitted_so_far"]==3
            assert admission["all_C25_original_endpoints_admitted_so_far"]==6
        assert admission["new_pairs"]==count
        assert admission["new_endpoints"]==spec["added_endpoint_symbols"]==ADMISSION_ENDPOINT_COUNTS[j]
        assert admission["new_member_bytes"]==spec["added_raw_member_bytes"]==(4129544,298137)[j]
        assert admission["original_attempt_reinvoked"] is False
        assert admission["new_proof_invocations"]==0
        assert admission["C25_frozen364_unchanged"] is True
        assert admission["C26_frozen369_unchanged"] is True
        assert admission["actual196_resolved"] is False
        original=admission["original"]
        assert original==spec["original"]
        assert original["source_commit"]=="53208d513ce2803c5017c387a45e1402ee6b26a1"
        assert original["attempt"]==1 and original["group"]==group
        assert original["run_id"]==51874070642
        assert original["workflow_id"]==468622917
        assert original["job_id"]==(160377808510,160377808447)[j]
        assert original["job_conclusion"]==spec["original_job_conclusion"]==("failure","success")[j]
        assert spec["original_fixed_pairs"]==364 and spec["original_fixed_files"]==728
        assert spec["original_failed_count"]==(1,0)[j] and spec["original_blocked_count"]==(6,0)[j]
        items=admission["admitted"]
        selected=pairs[pair_offset:pair_offset+count]
        assert len(items)==len(selected)==count
        subtotal=0;local_endpoints=[]
        for i,(pair,item) in enumerate(zip(selected,items)):
            record=new_registry["pairs"][offset+i]
            name=item["module"]
            assert name==pair["module"]==record["module"] and name not in bound
            assert pair["admission_id"]==admission_id and pair["root_admission"]==spec["pin"]
            assert pair["complete_root_record"]==item and pair["registry_record"]==record
            assert pair["group"]==group and pair["index"]==item["index"]==i
            assert pair["original_source"]==original["source_commit"]
            assert pair["original_run_id"]==original["run_id"]
            assert pair["original_attempt"]==original["attempt"]==1
            assert pair["original_fixed_pairs"]==364 and pair["original_fixed_files"]==728
            assert record["provenance"]==[spec["source_registry_provenance"]]
            assert spec["source_registry_provenance"]=="original_continuation25_"+group+"_strict_replay_audit"
            authority={"module":name,"admission_id":admission_id,"root_admission":spec["pin"],
                       "group":group,"original_index":i,"original_input_pairs":364}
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
            target=item[spec["target_key"]]
            assert target["mode"]=="100644"
            assert target["path"]==pair["original_target"]["path"]=="gate/target-"+str(i)+".json"
            for field in ("blob","sha256","bytes"):
                assert target[field]==pair["original_target"][field]
            expected_names=[prefix+str(i) for prefix in
                            ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")]
            stages=pair["original_stages"]
            assert len(stages)==len(item["stages"])==3
            assert [stage["name"] for stage in stages]==expected_names
            for stage,root_stage in zip(stages,item["stages"]):
                assert stage["root_stage_record"]==root_stage
                assert root_stage["name"]==stage["name"] and root_stage["exit_code"]==0
                assert root_stage["receipt_sha256"]==stage["receipt"]["sha256"]
                assert root_stage["log_sha256"]==stage["log"]["sha256"]
                receipt=stage["original_receipt"]
                receipt_bytes=stage["original_receipt_text"].encode("utf-8")
                assert digest(receipt_bytes)==stage["receipt"]["sha256"]
                assert git_blob(receipt_bytes)==stage["receipt"]["blob"]
                assert len(receipt_bytes)==stage["receipt"]["bytes"]
                assert json.loads(receipt_bytes)==receipt
                assert type(stage["exit_code"]) is int and stage["exit_code"]==0
                assert receipt["name"]==stage["name"]
                assert receipt["status"]=="passed" and receipt["exit_code"]==0
                assert receipt["wall_timeout"] is False
                assert receipt["command"]==stage["original_command"]
                assert receipt["log_sha256"]==stage["log"]["sha256"]
                assert receipt["cpu_limit_seconds"]==stage["strict_limit_observation"]["cpu_limit_seconds"]==1200
                assert receipt["wall_limit_seconds"]==stage["strict_limit_observation"]["wall_limit_seconds"]==1210
                assert receipt["address_space_limit_bytes"]==stage["strict_limit_observation"]["address_space_limit_bytes"]==8589934592
                assert receipt["LEAN_NUM_THREADS"]==stage["strict_limit_observation"]["LEAN_NUM_THREADS"]=="1"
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
            local_endpoints.extend(item["endpoints"])
            bound[name]=authority
        assert subtotal==spec["added_raw_member_bytes"]
        assert len(local_endpoints)==len(set(local_endpoints))==ADMISSION_ENDPOINT_COUNTS[j]
        total+=subtotal;endpoint_names.extend(local_endpoints)
        offset+=count;pair_offset+=count;previous_pin=spec["registry_after"]
    assert offset==372 and pair_offset==len(bound)==3
    assert previous_pin==manifest["new_registry"]
    assert total==ADDED_RAW_BYTES
    assert len(endpoint_names)==len(set(endpoint_names))==6
    # Reuse the two immutable original C25 Root admissions; no proof execution.
    return bound

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify exact369, add six fresh files, then verify all744 original members."""
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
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
    assert manifest["schema"]=="p196.accepted369-to372.exact-hydration-delta-manifest.v1"
    assert manifest["status"]=="ROOT_ADMITTED_DATA_PREPARED_HYDRATION_NOT_INVOKED"
    assert manifest["repository"]==REPOSITORY
    assert manifest["old_count"]==369 and manifest["new_count"]==372
    assert manifest["added_pairs"]==3 and manifest["member_count"]==6
    assert manifest["final_member_count"]==744 and manifest["admitted_endpoint_symbols"]==6
    assert manifest["raw_member_bytes"]==ADDED_RAW_BYTES
    assert manifest["base_raw_member_bytes"]==BASE_RAW_BYTES
    assert manifest["final_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert manifest["old_pair_records_and_order_unchanged"] is True
    assert manifest["old369_module_map_records_and_order_unchanged"] is True
    assert manifest["base"]["existing_pairs"]==369
    assert manifest["base"]["total_restoration_stages"]==18
    assert manifest["base"]["unchanged_restoration_stages"]==17
    assert manifest["base"]["accepted299_transport_revision"]==ACCEPTED299_TRANSPORT_PINS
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
    assert manifest["C23_results_consumed"] is True
    assert manifest["C23_only_three_root_admitted_original_pairs_consumed"] is True
    assert manifest["frozen_C24_361_inputs_unchanged"] is True
    assert manifest["C24_results_consumed"] is True
    assert manifest["C24_only_five_root_admitted_original_pairs_consumed"] is True
    assert manifest["frozen_C25_364_inputs_unchanged"] is True
    assert manifest["C25_results_consumed"] is True
    assert manifest["C25_only_three_root_admitted_original_pairs_consumed"] is True
    assert manifest["frozen_C26_369_inputs_unchanged"] is True
    assert manifest["C26_results_consumed"] is False
    assert manifest["global373_phase9_late_included"] is False
    assert manifest["root_admission_causal49_not_hydrated"] is True
    assert manifest["all_old_hydration_helpers_and_bundles_unchanged"] is False
    assert manifest["all_old_hydration_bundles_unchanged"] is True
    assert manifest["all_other17_hydration_helpers_unchanged"] is True
    assert manifest["whole_standalone_blob_published"] is False
    assert manifest["record_mode"]==0o444
    old_registry,new_registry=json.loads(oldb),json.loads(newb)
    old,old_expected=registry_members(old_registry,369)
    new,new_expected=registry_members(new_registry,372)
    assert new_registry["pairs"][:369]==old_registry["pairs"]
    assert all(new.get(name)==record for name,record in old.items())
    assert list(new)[:369]==list(old)
    added=set(new)-set(old)
    assert len(added)==3
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==6 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert len(old_identities)==738 and old_total==BASE_RAW_BYTES
    assert len({identity[:2] for identity in old_identities.values()})==738
    for rel in delta_expected:
        path=destination/safe(rel)
        assert not path.exists() and not path.is_symlink()
    admissions=[json.loads(fetch_blob(item["pin"])) for item in ROOT_ADMISSION_PINS]
    admitted=verify_root_admissions(admissions,manifest,old_registry,new_registry)
    assert set(admitted)==added
    bundle=manifest["bundle"]
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    parts=manifest["parts"]
    assert len(parts)==4 and [p["index"] for p in parts]==list(range(4))
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray();fetched=[]
    for part in parts:
        assert part["offset"]==len(raw)
        raw.extend(fetch_blob(part))
        fetched.append({key:part[key] for key in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    assert git_blob(raw)==bundle["blob"]
    packet=json.loads(raw)
    assert packet["schema"]=="p196.accepted369-to372.original-three-pair-portable.v1"
    assert packet["status"]=="ROOT_ADMITTED_ORIGINAL_BYTES_NO_PROOF_REEXECUTION"
    assert packet["repository"]==REPOSITORY
    assert packet["previous_registry"]==manifest["base"]["registry"]
    assert packet["successor_registry"]==manifest["new_registry"]
    assert packet["root_admissions"]==ROOT_ADMISSION_PINS
    assert packet["member_provenance"]==manifest["member_provenance"]
    assert packet["old_count"]==369 and packet["new_count"]==372
    assert packet["additional_pairs"]==3 and packet["member_count"]==6
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["original_groups"]==manifest["original_groups"]
    assert packet["original_root_proof_audits_reused"] is True
    assert packet["full_original_input_payload_audits_duplicated"] is False
    assert packet["compressed_data_strings_preserved_exactly"] is True
    assert packet["encoding_label_normalized_from"]=="zlib+base64"
    assert packet["standalone_member_blob_publication_claimed"] is False
    assert packet["proof_invocations"]==0 and packet["original_bytes_changed"] is False
    originals={(item["admission_id"],item["group"]):item for item in manifest["original_groups"]}
    assert len(originals)==len(manifest["original_groups"])==2
    files=packet["files"]
    assert len(files)==6 and set(files)==set(delta_expected)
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
    assert len(members)==len(final_identities)==744 and total==TOTAL_RAW_BYTES
    assert len({identity[:2] for identity in final_identities.values()})==744
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    result={"schema":"p196.accepted369-to372.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED372_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "old_registry_sha256":OLD_REGISTRY_SHA,"new_registry_sha256":NEW_REGISTRY_SHA,
            "root_admissions":ROOT_ADMISSION_PINS,"accepted_pairs":372,"added_pairs":3,
            "members":744,"member_bindings":members,"raw_member_bytes":total,
            "added_raw_member_bytes":added_total,"base_raw_member_bytes":old_total,
            "fetched_parts":fetched,"old369_bytes_modes_inodes_unchanged":True,
            "old369_pair_records_and_prefix_order_unchanged":True,
            "original_root_proof_audits_reused":True,
            "full_original_input_payload_audits_duplicated":False,
            "portable_raw_members_validated":6,"admitted_endpoint_symbols":6,
            "original_groups":manifest["original_groups"],
            "original_terminal_outcomes":manifest["original_terminal_outcomes"],
            "materialization":"6_fresh_readonly_files_added_to_exact369",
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
            "frozen_C23_360_inputs_changed":False,"C23_outputs_consumed":True,
            "only_root_admitted_C23_original_pairs_consumed":True,
            "frozen_C24_361_inputs_changed":False,"C24_outputs_consumed":True,
             "only_root_admitted_C24_original_pairs_consumed":True,
             "frozen_C25_364_inputs_changed":False,"C25_outputs_consumed":True,
              "only_root_admitted_C25_original_pairs_consumed":True,
              "frozen_C26_369_inputs_changed":False,"C26_outputs_consumed":False,
              "global373_phase9_late_included":False,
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
