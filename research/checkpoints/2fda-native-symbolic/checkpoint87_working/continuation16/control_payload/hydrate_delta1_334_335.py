#!/usr/bin/env python3
"""Data-only addition of one original13 root-admitted pair above exact334."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="3d55697aefebae025fcba24edb518c15ea4f5360"
MANIFEST_SHA="1d0d351e4d03cd82a94ab9101bbe22ba99465168c111d7b266dd6886b5d9537b"
OLD_REGISTRY_SHA="0a2c320af8694b2b48c63ff6b84f54f0e373ee23e4e8d4d9aea39b77b1c7fda1"
NEW_REGISTRY_SHA="3dd0f92c3e7e5ff72c85c0d003066b602f9163a76c552af46ce13f7f66feb046"
BUNDLE_SHA="cc0056b9a829df9e003c91c33e07dcc2d9240638a6e2bd19061332685643a78d"
BUNDLE_BYTES=266569
BASE_RAW_BYTES=213341135
ADDED_RAW_BYTES=596222
TOTAL_RAW_BYTES=213937357
EVIDENCE_RAW_BYTES=596222
ROOT_ADMISSION_PIN={"blob":"e2aee04beb290d51b7b9fdc181bd6c5d6fe7acd9","sha256":"eb026c6896f34e3792183b3e112a937235dfe1018fb887652979452855a93583","bytes":26273}
BASE_LAYER_PINS={"manifest":{"blob":"33e4f2fec1db22a7484846ccf30d3b2d07e6982d","sha256":"47f5eb226887d7e6c69c10f172d8b95520757a3e69f793dff7f8250ac130fbb3","bytes":18202},"helper":{"blob":"1dedc35b79eb8b5447048035a6bf4bc3e5827b84","sha256":"e70160f449028a9b0dddf1f60817cd80672ffc5bd9040666614c3c16a124dcd6","bytes":21998},"review":{"blob":"2462f9ea73e1cfc274fa811b5fb457da91d0e48c","sha256":"bd0f3e4230681a12da6088d3ad18e827f26222e3c8364cb9bbd3dccaf1c48d80","bytes":65505}}
ORIGINAL_SOURCE="b8a8c24746b959c7886c48ad6775e0264927f0b6"
ORIGINAL_RUN=51802693915
ORIGINAL_REPORT="701c27ab0c5fe06333e9982233a283e159cb4d82"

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
             "User-Agent":"p196-exact-accepted334-to335-data-hydration"}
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
    assert admission["schema"]=="p196.continuation13.original-terminal-root-admission.v1"
    assert admission["status"]=="ROOT_ACCEPTED_ONE_ORIGINAL_COMPLETE_TRIPLE_AND_PRESERVED_TWO_FAILURES"
    assert admission["repository"]==REPOSITORY and admission["p196_status"]=="UNRESOLVED"
    assert admission["prior_registry"]==manifest["base"]["registry"]
    assert admission["new_registry"]==manifest["new_registry"]
    assert admission["accepted_totals"]=={
        "cap_pairs":335,"cap_post_v13_modules":171,"cap_audited_endpoints":430,
        "causal_pairs":44}
    assert new_registry["pairs"][:334]==old_registry["pairs"]
    assert admission["source_commit"]==ORIGINAL_SOURCE
    run=admission["original_run"]
    assert run["id"]==ORIGINAL_RUN and run["attempt"]==1
    assert run["workflow_id"]==468145064
    assert run["status"]=="completed" and run["conclusion"]=="failure" and run["rerun"] is False
    assert admission["report_chain"][-1]==ORIGINAL_REPORT
    assert admission["check_count"]==len(admission["checks"])==58
    assert all(check["passed"] is True for check in admission["checks"])
    assert admission["execution_by_review"]=={
        "lean":0,"replay":0,"axiom_audit":0,"helper":0,"workflow":0}
    execution=admission["original_execution"]
    assert execution["strict_target_attempts"]==3
    assert execution["completed_strict_replay_imported_audit_triples"]==1
    assert execution["accepted_proofs_rebuilt"] is False
    assert execution["accepted_proofs_replayed"] is False
    assert execution["solver_queries"]==0
    raw=admission["raw_evidence"]
    assert raw["compact_record_count"]==len(raw["compact_records"])==26
    assert raw["compact_record_bytes"]==2200003
    assert any(record["path"]=="twelve/complete-prefix.json" and
               all(record[key]==manifest["original_complete_prefix"][key]
                   for key in ("blob","sha256","bytes"))
               for record in raw["primary_records"])
    terminal=admission["terminal_outcomes"]
    assert terminal==manifest["original_terminal_outcomes"]
    assert set(terminal)=={"thirteen","twelve","totals"}
    assert terminal["totals"]=={
        "complete":1,"failed":2,"blocked":31,"completed_endpoints":2}
    assert terminal["thirteen"]["complete"]==[]
    assert len(terminal["thirteen"]["blocked"])==5 and len(terminal["twelve"]["blocked"])==26
    assert terminal["thirteen"]["failed"]==[
        "P196.NeutralNineCap.EightBulkThirteenTenThreePredecessors"]
    assert terminal["twelve"]["failed"]==[
        "P196.NeutralNineCap.EightBulkSeventeenTwelvePredecessors"]
    assert admission["frozen_C14"]=={
        "input_pairs":334,"targets":15,"endpoints":44,
        "current335_does_not_mutate_frozen_snapshot":True}
    assert admission["causal44_unchanged"] is True
    admitted=admission["new_pairs"]
    assert len(admitted)==len(manifest["pairs"])==1 and admitted==manifest["pairs"]
    names=[item["module"] for item in admitted]
    assert names==["P196.NeutralNineCap.EightBulkFiveEighteenTwelveExclusion"]
    assert names==[item["module"] for item in new_registry["pairs"][334:]]
    assert terminal["twelve"]["complete"]==names
    assert [item["group"] for item in admitted]==["twelve"]
    endpoint_count=0
    for index,(item,record) in enumerate(zip(admitted,new_registry["pairs"][334:])):
        assert item["receipt"]["path"]=="gate/target-"+str(index)+".json"
        assert item["original_report_subtree"]=="291802c8fadd5fa5284fab398a2dd0cff1f99df8"
        assert item["completed_predecessors"]==[] and item["predecessor_objects"]=={}
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            member=item[kind]
            assert member["path"]=="gate/payload/"+prefix+item["module"].replace(".","/")+extension
            assert member["sha256"]==record[kind+"_sha256"]
            assert re.fullmatch(r"[0-9a-f]{64}",member["sha256"])
            assert re.fullmatch(r"[0-9a-f]{40}",member["blob"])
            assert 0<member["bytes"]<=ADDED_RAW_BYTES
        assert re.fullmatch(r"[0-9a-f]{64}",item["receipt"]["sha256"])
        assert len(set(item["endpoints"]))==len(item["endpoints"])==2
        assert set(item["axioms"])==set(item["endpoints"])
        assert all(set(values)==set(("propext","Classical.choice","Quot.sound"))
                   for values in item["axioms"].values())
        assert [stage["name"] for stage in item["stages"]]==[
            "strict-build-"+str(index),"official-same-object-replay-"+str(index),
            "audit-imported-endpoints-"+str(index)]
        assert all(stage["exit_code"]==0 for stage in item["stages"])
        endpoint_count+=len(item["endpoints"])
    assert endpoint_count==2
    # Reuse the exact original26-record admission; never reconstruct or rerun it.
    return {item["module"]:item for item in admitted}

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify exact334, add two fresh files, then verify all670 original members."""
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
    assert manifest["schema"]=="p196.accepted334-to335.exact-hydration-delta-manifest.v1"
    assert manifest["status"]=="ROOT_ADMITTED_DATA_PREPARED_HYDRATION_NOT_INVOKED"
    assert manifest["repository"]==REPOSITORY
    assert manifest["old_count"]==334 and manifest["new_count"]==335
    assert manifest["member_count"]==2 and manifest["raw_member_bytes"]==ADDED_RAW_BYTES
    assert manifest["base_raw_member_bytes"]==BASE_RAW_BYTES
    assert manifest["final_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert manifest["old_pair_records_and_order_unchanged"] is True
    assert manifest["base"]["existing_pairs"]==334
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
    assert manifest["frozen_C14_334_inputs_unchanged"] is True
    assert manifest["current_causal45_excluded"] is True
    assert manifest["whole_standalone_blob_published"] is True
    assert manifest["record_mode"]==0o444
    original=manifest["original_run"]
    assert original["source"]==ORIGINAL_SOURCE and original["run"]==ORIGINAL_RUN
    assert original["attempt"]==1 and original["final_report"]==ORIGINAL_REPORT
    assert original["group_statuses"]=={"thirteen":"failed","twelve":"failed"}
    assert original["complete_by_group"]=={"thirteen":0,"twelve":1}
    assert original["failed_targets"]==2 and original["blocked_targets"]==31
    assert original["original_input_pairs"]==331 and original["original_input_files"]==662
    assert original["only_completed_prefixes_admitted"] is True
    old_registry,new_registry=json.loads(oldb),json.loads(newb)
    old,old_expected=registry_members(old_registry,334)
    new,new_expected=registry_members(new_registry,335)
    assert new_registry["pairs"][:334]==old_registry["pairs"]
    assert all(new.get(name)==record for name,record in old.items())
    assert list(new)[:334]==list(old)
    added=set(new)-set(old)
    assert len(added)==1
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==2 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert len(old_identities)==668 and old_total==BASE_RAW_BYTES
    assert len({identity[:2] for identity in old_identities.values()})==668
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
    assert len(parts)==1 and [p["index"] for p in parts]==[0]
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray();fetched=[]
    for part in parts:
        raw.extend(fetch_blob(part))
        fetched.append({key:part[key] for key in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    assert git_blob(raw)==bundle["blob"]
    packet=json.loads(raw)
    assert packet["schema"]=="p196.original13.accepted-one-pair-portable.v1"
    assert packet["status"]=="ROOT_ADMITTED_ORIGINAL_BYTES_NO_PROOF_REEXECUTION"
    assert packet["repository"]==REPOSITORY
    assert packet["previous_registry"]==manifest["base"]["registry"]
    assert packet["successor_registry"]==manifest["new_registry"]
    assert packet["root_admission"]==ROOT_ADMISSION_PIN
    assert packet["old_count"]==334 and packet["new_count"]==335
    assert packet["additional_pairs"]==1 and packet["member_count"]==2
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["original_source"]==ORIGINAL_SOURCE
    assert packet["original_run_id"]==ORIGINAL_RUN and packet["original_attempt"]==1
    assert packet["original_report_commit"]==ORIGINAL_REPORT
    assert packet["original_complete_prefix"]==manifest["original_complete_prefix"]
    assert packet["root26_record_proof_audit_reused"] is True
    assert packet["root26_record_proof_audit_duplicated"] is False
    assert packet["proof_invocations"]==0 and packet["original_bytes_changed"] is False
    files=packet["files"]
    assert len(files)==2 and set(files)==set(delta_expected)
    decoded={};added_total=0
    for rel,(name,kind,wanted) in sorted(delta_expected.items()):
        safe(rel)
        record=files[rel];authority=admitted[name]
        assert record["module"]==name and record["kind"]==kind
        assert record["sha256"]==wanted==authority[kind]["sha256"]
        assert record["bytes"]==authority[kind]["bytes"] and record["mode"]==0o444
        assert record["blob"]==authority[kind]["blob"]
        assert record["group"]==authority["group"] and record["index"]==list(admitted).index(name)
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
    assert len(members)==len(final_identities)==670 and total==TOTAL_RAW_BYTES
    assert len({identity[:2] for identity in final_identities.values()})==670
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    for path,wanted,body,identity in controls:
        observed,observed_identity=control_snapshot(path,wanted)
        assert observed==body and observed_identity==identity
    result={"schema":"p196.accepted334-to335.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED335_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "old_registry_sha256":OLD_REGISTRY_SHA,"new_registry_sha256":NEW_REGISTRY_SHA,
            "root_admission":ROOT_ADMISSION_PIN,"accepted_pairs":335,"added_pairs":1,
            "members":670,"member_bindings":members,"raw_member_bytes":total,
            "added_raw_member_bytes":added_total,"base_raw_member_bytes":old_total,
            "fetched_parts":fetched,"old334_bytes_modes_inodes_unchanged":True,
            "old334_pair_records_and_prefix_order_unchanged":True,
            "root26_raw_record_proof_audit_reused":True,
            "root26_raw_record_audit_duplicated":False,
            "portable_raw_members_validated":2,"admitted_endpoint_symbols":2,
            "original_run_id":ORIGINAL_RUN,"original_run_attempt":1,
            "original_group_statuses":original["group_statuses"],
            "original_complete_by_group":original["complete_by_group"],
            "original_failed_targets":2,"original_blocked_targets":31,
            "original_report_commit":ORIGINAL_REPORT,
            "materialization":"two_fresh_readonly_files_added_to_exact334",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "standalone_bundle_blob_published":True,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_failure_statuses_changed":False,
            "original_root_receipt_reconstructed":False,"old_hydration_layers_rewritten":False,
            "failed_or_blocked_targets_included":False,"pending_repairs_included":False,
            "causal44_inputs_changed":False,"current_causal45_included":False,
            "frozen_C14_334_inputs_changed":False,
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
