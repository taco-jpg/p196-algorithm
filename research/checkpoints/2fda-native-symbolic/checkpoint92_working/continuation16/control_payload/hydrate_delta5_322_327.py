#!/usr/bin/env python3
"""Data-only addition of five original10 root-admitted pairs above exact322."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="7cf0b42eb803bb0eb657bea81ff76a52af4ed245"
MANIFEST_SHA="82b9a86db830842cfdd016fc71b30ca61264a8083f2518ba2f440b081486af25"
OLD_REGISTRY_SHA="16e27e8c3aeb58249a76dc497eaf77dd5f468e3713a596c5eb739b022d5453ea"
NEW_REGISTRY_SHA="ac04f5b1ba01902eb7bc1a4aeae58df2c8c1a078f306c0a9963163590588a61b"
BUNDLE_SHA="c0014e57dbdf59e3efba1f0e3025bb69ac9c2f2c786b3f71367108823e47b289"
BUNDLE_BYTES=2435758
BASE_RAW_BYTES=194115707
ADDED_RAW_BYTES=5487402
TOTAL_RAW_BYTES=199603109
EVIDENCE_RAW_BYTES=5487402
ROOT_ADMISSION_PIN={"blob":"98071bf1753d066581cd92ff6acd58e9425ee21e","sha256":"ba6d96c64c5063fd25846f184234b8b473e88f1156fe7b6f2bd20db1aa9835fe","bytes":15679}
BASE_LAYER_PINS={"manifest":{"blob":"5e20274b342496109e53a0d411d204afc3ee0d38","sha256":"78f930783872b451f109fe735b08e7e06f854977831552404689fd6e803baf54","bytes":60201},"helper":{"blob":"8767ea30f1da60345efae77ee551fd7780212a8b","sha256":"4c31263c9628bc7b3b38abf7b3459c677dc935a14a4766ad2a51173009fdb758","bytes":32508},"review":{"blob":"3b5f449e8025087ae0aa61b2752be39f9bf19070","sha256":"12a6454ba2c1262dbaae0daf6afb7703d711b72d4b6ab2adbfe2f96f4247f9ad","bytes":34830}}
ORIGINAL_SOURCE="966a79953336884a051b362486f6fb65e64d4d75"
ORIGINAL_RUN=51766594474
DATA_OBSERVER_RUN=51773158718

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
             "User-Agent":"p196-exact-accepted322-to327-data-hydration"}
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
    assert admission["schema"]=="p196.original10.root-persisted-prefix-admission.v1"
    assert admission["status"]=="PASS_ROOT_ADMISSION_FIVE_ORIGINAL_COMPLETED_PAIRS"
    assert admission["repository"]==REPOSITORY and admission["conjecture_status"]=="UNRESOLVED"
    assert admission["previous_registry"]==manifest["base"]["registry"]
    assert admission["successor_registry"]==manifest["new_registry"]
    assert admission["previous_pair_count"]==322 and admission["accepted_pair_count"]==327
    assert admission["accepted_additions"]==5 and admission["new_endpoint_symbols"]==13
    assert new_registry["pairs"][:322]==old_registry["pairs"]
    assert admission["original_source"]==ORIGINAL_SOURCE
    assert admission["original_run_id"]==ORIGINAL_RUN and admission["original_attempt"]==1
    assert admission["original_four_jobs_conclusion"]=="failure"
    assert admission["data_observer"]==manifest["data_observer"]
    observer=admission["data_observer"]
    assert observer["status"]=="PASS" and observer["conclusion"]=="success"
    assert observer["run"]==DATA_OBSERVER_RUN and observer["attempt"]==1
    assert observer["all_four_jobs_success"] is True
    assert observer["source_or_original_files_changed"] is False
    assert observer["source"]=="96251b39ed356cc923f1972b09e943d3ef90a430"
    for key in ("root_new_compiler_calls","root_new_replay_calls","root_new_audit_calls",
                "observer_proof_calls","original_runs_redispatched"):
        assert admission["execution"][key]==0
    reports=admission["source_reports"]
    assert set(reports)=={"fourteen_one","twelve"}
    assert reports["fourteen_one"]["raw_records_rehashed"]==343
    assert reports["fourteen_one"]["raw_record_bytes"]==16076909
    assert reports["twelve"]["raw_records_rehashed"]==342
    assert reports["twelve"]["raw_record_bytes"]==12485740
    assert admission["excluded"]["failed_targets"]==4
    assert admission["excluded"]["blocked_targets"]==45
    assert admission["excluded"]["pending_sources"]==49
    admitted=admission["admitted"]
    assert len(admitted)==len(manifest["pairs"])==5
    names=[p["module"] for p in admitted]
    assert len(set(names))==5 and names==[p["module"] for p in new_registry["pairs"][322:]]
    assert [p["group"] for p in admitted]==["fourteen_one"]*4+["twelve"]
    endpoint_count=0
    for item,pair,record in zip(admitted,manifest["pairs"],new_registry["pairs"][322:]):
        assert {key:item[key] for key in pair}==pair
        assert item["source_sha256"]==record["source_sha256"]
        assert item["object_sha256"]==record["object_sha256"]
        assert item["stage_count"]==3 and item["raw_record_hashes_previously_recomputed"] is True
        assert re.fullmatch(r"[0-9a-f]{64}",item["target_receipt_sha256"])
        assert len(set(item["endpoints"]))==len(item["endpoints"])
        assert set(item["axioms"])==set(item["endpoints"])
        assert all(set(v)<=set(("propext","Classical.choice","Quot.sound"))
                   for v in item["axioms"].values())
        prefix=("_temp/p196-hosted-registry-continuation10/outputs/"
                "hosted_registry_continuation10_"+item["group"]+"_attempt01/payload/")
        assert item["source_record"]==prefix+"sources/"+item["module"].replace(".","/")+".lean"
        assert item["object_record"]==prefix+"lib/"+item["module"].replace(".","/")+".olean"
        endpoint_count+=len(item["endpoints"])
    assert endpoint_count==13
    # The exact admission is the authority for the prior685-record proof-data audit.
    # This hydrator does not rerun or duplicate that audit.
    return {item["module"]:item for item in admitted}

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify exact322, add ten fresh files, then verify all654 original members."""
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
    assert manifest["schema"]=="p196.accepted322-to327.exact-hydration-delta-manifest.v1"
    assert manifest["status"]=="ROOT_ADMITTED_DATA_PREPARED_HYDRATION_NOT_INVOKED"
    assert manifest["repository"]==REPOSITORY
    assert manifest["old_count"]==322 and manifest["new_count"]==327
    assert manifest["member_count"]==10 and manifest["raw_member_bytes"]==ADDED_RAW_BYTES
    assert manifest["old_pair_records_and_order_unchanged"] is True
    assert manifest["base"]["existing_pairs"]==322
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
    assert manifest["all_four_successor_repairs_excluded"] is True
    assert manifest["causal40_input_packet_unchanged"] is True
    assert manifest["record_mode"]==0o444
    original=manifest["original_run"]
    assert original["source"]==ORIGINAL_SOURCE and original["run"]==ORIGINAL_RUN
    assert original["attempt"]==1 and original["all_jobs_conclusion"]=="failure"
    assert original["only_completed_prefixes_admitted"] is True
    old_registry,new_registry=json.loads(oldb),json.loads(newb)
    old,old_expected=registry_members(old_registry,322)
    new,new_expected=registry_members(new_registry,327)
    assert new_registry["pairs"][:322]==old_registry["pairs"]
    assert all(new.get(name)==record for name,record in old.items())
    assert list(new)[:322]==list(old)
    added=set(new)-set(old)
    assert len(added)==5
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==10 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert len(old_identities)==644 and old_total==BASE_RAW_BYTES
    assert len({identity[:2] for identity in old_identities.values()})==644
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
    assert packet["schema"]=="p196.original10.accepted-five-pair-portable.v1"
    assert packet["status"]=="ROOT_ADMITTED_ORIGINAL_BYTES_NO_PROOF_REEXECUTION"
    assert packet["repository"]==REPOSITORY
    assert packet["previous_registry"]==manifest["base"]["registry"]
    assert packet["successor_registry"]==manifest["new_registry"]
    assert packet["root_admission"]==ROOT_ADMISSION_PIN
    assert packet["old_count"]==322 and packet["new_count"]==327
    assert packet["additional_pairs"]==5 and packet["member_count"]==10
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["original_source"]==ORIGINAL_SOURCE
    assert packet["original_run_id"]==ORIGINAL_RUN and packet["original_attempt"]==1
    assert packet["data_observer_run_id"]==DATA_OBSERVER_RUN and packet["data_observer_attempt"]==1
    assert packet["proof_invocations"]==0 and packet["original_bytes_changed"] is False
    files=packet["files"]
    assert len(files)==10 and set(files)==set(delta_expected)
    decoded={};added_total=0
    for rel,(name,kind,wanted) in sorted(delta_expected.items()):
        safe(rel)
        record=files[rel];authority=admitted[name]
        assert record["module"]==name and record["kind"]==kind
        assert record["sha256"]==wanted==authority[kind+"_sha256"]
        assert record["bytes"]==authority[kind+"_bytes"] and record["mode"]==0o444
        body=bounded_decode(record)
        if kind=="source":
            assert git_blob(body)==authority["source_blob"]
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
    assert len(members)==len(final_identities)==654 and total==TOTAL_RAW_BYTES
    assert len({identity[:2] for identity in final_identities.values()})==654
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    result={"schema":"p196.accepted322-to327.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED327_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "old_registry_sha256":OLD_REGISTRY_SHA,"new_registry_sha256":NEW_REGISTRY_SHA,
            "root_admission":ROOT_ADMISSION_PIN,"accepted_pairs":327,"added_pairs":5,
            "members":654,"member_bindings":members,"raw_member_bytes":total,
            "added_raw_member_bytes":added_total,"base_raw_member_bytes":old_total,
            "fetched_parts":fetched,"old322_bytes_modes_inodes_unchanged":True,
            "old322_pair_records_and_prefix_order_unchanged":True,
            "root685_raw_record_proof_audit_reused":True,
            "root685_raw_record_audit_duplicated":False,
            "portable_raw_members_validated":10,"admitted_endpoint_symbols":13,
            "original_run_id":ORIGINAL_RUN,"original_run_attempt":1,
            "original_four_jobs_conclusion":"failure","data_observer_run_id":DATA_OBSERVER_RUN,
            "data_observer_attempt":1,"materialization":"ten_fresh_readonly_files_added_to_exact322",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "standalone_object_git_publication_claimed":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_failure_statuses_changed":False,
            "original_root_receipt_reconstructed":False,"old_hydration_layers_rewritten":False,
            "failed_or_blocked_targets_included":False,"pending_repairs_included":False,
            "causal40_inputs_changed":False,"later_results_included":False}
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
