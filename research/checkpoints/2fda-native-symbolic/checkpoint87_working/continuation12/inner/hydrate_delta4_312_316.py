#!/usr/bin/env python3
"""Data-only addition of four immutable accepted pairs to the exact312 base."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="45f5d5ce99f1884ae802d9fad7d9f8a63f81a31e"
SNAPSHOT_COMMIT="5892b1686e2fa4d911b420ca51bd90755985072f"
MANIFEST_SHA="813858f4682fd87ac78f64d053f4c838b9aed7b6a5b80b012ecfc5a81f177bf3"
OLD_REGISTRY_SHA="f1b6c7050a6fa05065826fa33c1fc193fb448b5fe2a5966ac86102204deadf47"
NEW_REGISTRY_SHA="0b007e5b27ae5ad2f396cfd7b6bbaa1b97926ac772df3e48f492a15e7993b388"
LEDGER_SHA="3335a563466e0d228fcfbb1d2b53e95f2d4f54407cd8e6a29074b0a3ad7b1481"
BUNDLE_SHA="42c8854ff8a751dedf652d1c32e1d74d2f804d98131214b79a0bc0588989a92a"
BUNDLE_BYTES=3788322
BASE_RAW_BYTES=182685678
ADDED_RAW_BYTES=3084988
TOTAL_RAW_BYTES=185770666
EVIDENCE_RAW_BYTES=11778559
EVIDENCE_RECORD_COUNT=195
ROOT_GROUPS={
 "twelve03":{"generation":"03","group":"twelve","inputs":309,"controls":87,"records":134,
  "registry_sha256":"16c06cd99f34c0bf4dc5591645c4cba196e421ce47d20e6f0eda8adf1aa855b6",
  "source_commit":"48870968bd819c0d794488615f1e5e8afca78c4a","run_id":"51724687211",
  "status":"failed","overlap":26,
  "root_receipt":("cca4471803f46363ac20601e2cdfaf46d7f7743a","042daa984e42229ab9b95156446fa36d6e02dc826bff97e74b40af0557da033f",184254)},
 "scalar04":{"generation":"04","group":"seventeen_scalar","inputs":310,"controls":62,"records":95,
  "registry_sha256":"4b215713567ff6a453aa9fee89ceba4fc0b4a62d14ca6f01305433a441bf4dbe",
  "source_commit":"fc98b6ffd42b91bac5a45faa0a3b16e6a4ea16af","run_id":"51729228952",
  "status":"passed","overlap":25,
  "root_receipt":("c0c82e0e7816adf9073a650debc3255139a23d1a","26d7efae366fa085551ae36f4bc4987bd7676ce280830c5724b22e38cd58b930",190303)}}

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
             "User-Agent":"p196-exact-accepted312-to316-data-hydration"}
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
    g=packet["groups"][group];fixed=ROOT_GROUPS[group]
    assert g==manifest["groups"][group]
    pin=packet["root_acceptance_receipts"][group]
    assert pin==manifest["root_acceptance_receipts"][group]==g["original_root_receipt"]
    assert (pin["blob"],pin["sha256"],pin["bytes"])==fixed["root_receipt"]
    assert pin["body_embedded"] is True and pin["reconstructed"] is False
    receipt=json.loads(evidence_pin(cache,pin))
    generation=fixed["generation"];input_count=fixed["inputs"]
    assert receipt["schema"]=="p196.root-original-hosted-continuation"+generation+"-acceptance.v1"
    assert receipt["status"]=="ACCEPT_COMPLETE_ORIGINAL_TRIPLES_ONLY"
    assert receipt["group"]==g["original_group"]==fixed["group"]
    assert receipt["input_count"]==g["input_count"]==input_count
    assert receipt["input_registry_sha256"]==g["input_registry_sha256"]==fixed["registry_sha256"]
    assert receipt["all"+str(2*input_count)+"_input_bytes_verified"] is True
    assert receipt["proof_tool_invocations_by_this_audit"]==0
    assert receipt["source_commit"]==g["original_source_commit"]==fixed["source_commit"]
    assert str(receipt["run_id"])==str(g["run_id"])==fixed["run_id"]
    assert receipt["run_attempt"]==g["run_attempt"]==1
    assert receipt["original_master_status_unchanged"]==g["original_master_status"]==fixed["status"]
    assert receipt["new_accepted_count"]==len(receipt["accepted_pairs"])==2
    assert receipt["new_endpoint_count"]==5
    assert receipt["original_failed_or_unattempted"]==g["failed_or_unattempted"]
    assert receipt["artifact_sha256"]==g["artifact"]["artifact_sha256"]
    records=g["records"]
    assert len(records)==g["record_count"]==fixed["records"]
    for path,wanted in records.items():
        safe(path);assert wanted in cache and digest(cache[wanted])==wanted
    prefix="_temp/p196-hosted-registry-continuation"+generation+"/"
    cp=prefix+"controls/"
    gp=prefix+"outputs/hosted_registry_continuation"+generation+"_"+fixed["group"]+"_attempt01/"
    assert g["original_control_prefix"]==cp and g["original_gate_prefix"]==gp
    controls=g["original_controls"]
    assert controls["count"]==len(controls["files"])==fixed["controls"]
    for rel,wanted in controls["files"].items():
        safe(rel)
        raw=cache[records[cp+rel]]
        assert len(raw)==wanted["bytes"] and digest(raw)==wanted["sha256"]
        assert git_blob(raw)==wanted["blob"]
    def original(rel):
        return json.loads(cache[records[rel]])
    plan=original(cp+"plans/"+fixed["group"]+".json")
    master=original(gp+"strict-object-verification.json")
    assert records[cp+"plans/"+fixed["group"]+".json"]==receipt["plan_sha256"]
    assert records[gp+"strict-object-verification.json"]==receipt["original_master_sha256"]
    assert master["status"]==fixed["status"]
    assert master["completed_targets"]==[p["module"] for p in receipt["accepted_pairs"]]
    assert master["source_plan_sha256"]==receipt["plan_sha256"]
    assert master["registry_sha256"]==fixed["registry_sha256"]
    assert master["accepted_input_count"]==len(plan["modules"])==input_count
    assert master["all"+str(input_count)+"_inputs_bound_to_root_registry"] is True
    assert master["all"+str(2*input_count)+"_readonly_inputs_verified"] is True
    assert master["existing_modules_recompiled"] is False
    assert master["existing_modules_replayed"] is False
    assert master["census_or_solver_invocations"]==0
    primary=json.loads(evidence_pin(cache,g["primary"]))
    secondary=json.loads(evidence_pin(cache,g["secondary"]))
    assert primary["group"]==secondary["group"]==fixed["group"]
    assert primary["status"]=="PRIMARY_ORIGINAL_DATA_BINDING_PASS_ROOT_ACCEPTANCE_REQUIRED"
    assert secondary["status"]=="PASS_ORIGINAL_PERSISTED_PREFIX_ONLY_ROOT_ACCEPTANCE_REQUIRED"
    assert primary["verified_persisted_prefix"]==secondary["completed_pairs"]==g["accepted_pairs"]
    assert len(g["accepted_pairs"])==2
    assert primary["actual_observer_process_exit_code"]==secondary["observer_actual_exit_code"]==0
    assert not primary["manifest_mismatches"] and not primary["driver_and_control_findings"]
    assert not primary["completed_prefix_validation_errors"]
    assert secondary["primary"]["blob"]==g["primary"]["blob"]
    assert secondary["original_master_status"]==fixed["status"]
    assert secondary["controller_compiler_checker_audit_helper_query_invocations"]==0
    assert secondary["ledger_additions_by_this_review"]==0 and secondary["original_bytes_mutated"] is False
    accepted=set()
    for index,(pair,a) in enumerate(zip(receipt["accepted_pairs"],g["accepted_pairs"])):
        name=a["module"]
        assert name==pair["module"] and name in new and name not in accepted
        accepted.add(name)
        assert plan["target_order"][index]==name
        target=original(gp+"target-"+str(index)+".json")
        assert master["targets"][name]==target
        assert records[gp+"target-"+str(index)+".json"]==pair["receipt_sha256"]==a["target_receipt"]["sha256"]
        assert pair["source_sha256"]==a["source_sha256"]==new[name]["source_sha256"]
        assert pair["object_sha256"]==a["object_sha256"]==new[name]["object_sha256"]
        assert pair["endpoints"]==a["endpoints"]
        assert [x["stage"] for x in pair["stages"]]==["build","replay","endpoint_audit"]
        assert [x["field"] for x in a["stages"]]==["build","replay","endpoint_audit"]
        for x,y in zip(pair["stages"],a["stages"]):
            assert x["stage"]==y["field"] and x["exit_code"]==y["exit_code"]==0
            assert x["receipt_sha256"]==y["receipt"]["sha256"]
            assert x["log_sha256"]==y["log"]["sha256"]
        planned=plan["targets"][name]
        assert planned["source_sha256"]==pair["source_sha256"]
        assert planned["endpoints"]==target["endpoints"]==pair["endpoints"]
        assert target["status"]=="passed" and target["stage"]=="complete"
        assert target["source_sha256"]==pair["source_sha256"]
        assert target["object_sha256"]==pair["object_sha256"]
        for flag in ("object_unchanged_after_replay","source_unchanged","object_unchanged","strict_object_and_replayed_object_identical"):
            assert target[flag] is True
        assert target["axioms"]==a["axioms"] and set(target["axioms"])==set(a["endpoints"])
        for values in target["axioms"].values():
            assert set(values)<=set(("propext","Classical.choice","Quot.sound"))
        for kind,rel in (("source",planned["source"]),("object",planned["object"])):
            assert records[gp+"payload/"+rel]==pair[kind+"_sha256"]
            raw=cache[records[gp+"payload/"+rel]]
            assert digest(raw)==pair[kind+"_sha256"] and len(raw)==a[kind+"_bytes"]
        for field,stem in (("build","strict-build-"),("replay","official-same-object-replay-"),("endpoint_audit","audit-imported-endpoints-")):
            stem+=str(index)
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
            secondary_stages=[x for x in secondary["completed_stages"] if x["module"]==name and x["field"]==field]
            assert len(secondary_stages)==1 and secondary_stages[0]["action"]==stage
    assert len(accepted)==2 and sum(len(a["endpoints"]) for a in g["accepted_pairs"])==5
    assert g["failed_or_unattempted"]==plan["target_order"][2:]
    assert accepted.isdisjoint(g["failed_or_unattempted"])
    for name in g["failed_or_unattempted"]:
        assert gp+"payload/"+plan["targets"][name]["object"] not in records
    checked=receipt["checked_original_files"]
    overlap=0
    for path,wanted in checked.items():
        if path in records:
            raw=cache[records[path]]
            assert digest(raw)==wanted["sha256"] and len(raw)==wanted["bytes"]
            overlap+=1
    assert overlap==g["root_receipt_embedded_record_overlap"]==fixed["overlap"]
    return accepted

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify the exact312 base, add eight fresh files, then verify all632."""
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
    assert manifest["schema"]=="p196.accepted312-to316.exact-hydration-delta-manifest.v1"
    assert manifest["repository"]==REPOSITORY
    assert manifest["snapshot"]["commit"]==SNAPSHOT_COMMIT
    assert manifest["snapshot"]["registry"]["blob"]==CHECKPOINT_REGISTRY_BLOB
    assert manifest["snapshot"]["registry"]["sha256"]==NEW_REGISTRY_SHA
    assert manifest["old_registry"]["count"]==312 and manifest["old_registry"]["sha256"]==OLD_REGISTRY_SHA
    assert manifest["new_registry"]["count"]==316 and manifest["new_registry"]["sha256"]==NEW_REGISTRY_SHA
    base=manifest["base"]
    assert base["unchanged"] is True and base["raw_member_bytes"]==BASE_RAW_BYTES
    assert base["accepted_pairs"]==312 and base["members"]==624
    assert base["original299_bundle_manifest"]["sha256"]=="13fe015544347d0551a2d44fcfcee874b1351982f721227cb9c55a1e44cbd772"
    assert base["delta11_manifest"]["sha256"]=="adc297f6455ab9b2a7d727c7d86e187124d1658f3db1795c85a30c506cde74e7"
    assert base["delta2_manifest"]["sha256"]=="52dad93386493d9c1fd9f2a45add589943485fa47162c5fabb94892a9a40a734"
    oldb=read_control(old_registry_path,OLD_REGISTRY_SHA)
    newb=read_control(new_registry_path,NEW_REGISTRY_SHA)
    old,old_expected=registry_members(json.loads(oldb),312)
    new,new_expected=registry_members(json.loads(newb),316)
    assert all(new.get(name)==record for name,record in old.items())
    added=set(new)-set(old)
    assert len(added)==4
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==8 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert old_total==BASE_RAW_BYTES
    for rel in delta_expected:
        path=destination/safe(rel)
        assert not path.exists() and not path.is_symlink()
    bundle=manifest["bundle"]
    assert bundle["schema"]=="p196.accepted312-to316.exact-readonly-delta-bundle.v1"
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    assert bundle["added_pairs"]==4 and bundle["member_count"]==8
    assert bundle["raw_member_bytes"]==ADDED_RAW_BYTES and bundle["total_raw_member_bytes"]==TOTAL_RAW_BYTES
    parts=manifest["parts"]
    assert len(parts)==3 and [p["index"] for p in parts]==[0,1,2]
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
    assert packet["added_pair_count"]==4 and packet["member_count"]==8
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["total_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert packet["proof_invocations"]==packet["accepted_proof_rebuilds"]==0
    assert packet["later_admissions_included"] is False
    assert packet["old_bundles_changed"] is False
    assert packet["original_root_receipt_bodies_included"] is True
    assert packet["original_root_receipts_reconstructed"] is False
    evidence=packet["evidence_records"]
    assert len(evidence)==packet["evidence_record_count"]==EVIDENCE_RECORD_COUNT
    assert manifest["evidence"]["unique_record_count"]==EVIDENCE_RECORD_COUNT
    cache={}
    for wanted,record in evidence.items():
        assert re.fullmatch(r"[0-9a-f]{64}",wanted) and record["sha256"]==wanted
        cache[wanted]=bounded_decode(record)
    assert sum(map(len,cache.values()))==packet["evidence_raw_bytes"]==EVIDENCE_RAW_BYTES
    assert manifest["evidence"]["raw_bytes"]==EVIDENCE_RAW_BYTES
    for label,body,wanted,count in (("old_registry",oldb,OLD_REGISTRY_SHA,312),("new_registry",newb,NEW_REGISTRY_SHA,316)):
        item=packet[label]
        assert item==manifest[label] and item["sha256"]==wanted and item["count"]==count
        assert evidence_pin(cache,item)==body
    ledger=json.loads(evidence_pin(cache,packet["live_root_ledger"]))
    assert packet["live_root_ledger"]==manifest["live_root_ledger"]
    assert packet["live_root_ledger"]["sha256"]==LEDGER_SHA
    assert ledger["status"]=="ACCEPTED316_COMPLETE_ORIGINAL_TRIPLES"
    assert ledger["accepted_pairs"]==316 and ledger["registry"]["sha256"]==NEW_REGISTRY_SHA
    assert ledger["earlier_live312"]["unchanged"] is True
    assert ledger["earlier_live312"]["registry"]["sha256"]==OLD_REGISTRY_SHA
    assert ledger["original_proof_reinvocations"]==ledger["accepted_proof_rebuilds"]==0
    assert ledger["original_outcomes_changed"] is False and ledger["secondary_publications_pending"] is False
    assert packet["pairs"]==manifest["pairs"]==[new[name] for name in sorted(added)]
    assert set(packet["groups"])==set(manifest["groups"])==set(ROOT_GROUPS)
    assert set(packet["root_acceptance_receipts"])==set(manifest["root_acceptance_receipts"])==set(ROOT_GROUPS)
    accepted=set()
    for group in ROOT_GROUPS:
        names=verify_original_group(packet,manifest,cache,group,new)
        assert names<=added and accepted.isdisjoint(names)
        accepted.update(names)
        prior=[x for x in ledger["groups"] if x["group"]==group]
        assert len(prior)==1 and prior[0]["root_audit_exit_code"]==0
        original=packet["root_acceptance_receipts"][group]
        assert prior[0]["root_receipt"]=={k:original[k] for k in ("blob","sha256","bytes")}
        original_body=json.loads(evidence_pin(cache,original))
        assert prior[0]["accepted_pairs"]==original_body["accepted_pairs"]
        assert prior[0]["original_master_status_unchanged"]==ROOT_GROUPS[group]["status"]
        assert prior[0]["proof_invocations"]==0
        for label,ledger_key in (("primary","primary_bindings"),("secondary","secondary_bindings")):
            bound=packet["groups"][group][label]
            assert ledger[ledger_key][group]=={k:bound[k] for k in ("blob","sha256","bytes")}
    assert accepted==added
    files=packet["files"]
    assert len(files)==8 and set(files)==set(delta_expected)==set(manifest["member_bindings"])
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
    assert len(members)==632 and total==TOTAL_RAW_BYTES
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    result={"schema":"p196.accepted312-to316.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED316_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,"manifest_sha256":MANIFEST_SHA,
            "bundle_sha256":BUNDLE_SHA,"old_registry_sha256":OLD_REGISTRY_SHA,
            "new_registry_sha256":NEW_REGISTRY_SHA,"accepted_pairs":316,
            "added_pairs":4,"members":632,"member_bindings":members,
            "raw_member_bytes":total,"added_raw_member_bytes":added_total,
            "base_raw_member_bytes":old_total,"fetched_parts":fetched,
            "old312_bytes_modes_inodes_unchanged":True,
            "materialization":"eight_fresh_readonly_files_added_to_exact_312",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_interruption_statuses_changed":False,
            "original_root_receipts_reconstructed":False,
            "later_results_included":False}
    with receipt_path.open("x") as output:
        json.dump(result,output,indent=2);output.write("\n")
    return result
