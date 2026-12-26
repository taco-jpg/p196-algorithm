#!/usr/bin/env python3
"""Data-only addition of four immutable accepted pairs above the exact318 base."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT_REGISTRY_BLOB="ed9d3335be624536d85f0e9de1ade576151d709a"
MANIFEST_SHA="78f930783872b451f109fe735b08e7e06f854977831552404689fd6e803baf54"
OLD_REGISTRY_SHA="ef61fab4bd5053595445dc20eb7d485f2c860dace8a780e4c0d46642cbb75610"
INTERMEDIATE_REGISTRY_SHA="8cb701b24e1f72c201ee875449ed09fc044f6c83fbbacd37afd2f2fa3dee3cd2"
NEW_REGISTRY_SHA="16e27e8c3aeb58249a76dc497eaf77dd5f468e3713a596c5eb739b022d5453ea"
BUNDLE_SHA="98de4ef16c02e84bd9fd96b7c05f280704c3f03f595fbe58404fe2f0b239182e"
BUNDLE_BYTES=3665447
BASE_RAW_BYTES=188112450
ADDED_RAW_BYTES=6003257
TOTAL_RAW_BYTES=194115707
EVIDENCE_RAW_BYTES=8152018
EVIDENCE_RECORD_COUNT=62
ROOT_ADMISSION_PINS={"original09":{"blob":"7a7550bfbc4c51380c502c4010f6f7407219bc7d","sha256":"258fcc0e414dfe2e8fb4b57d085e25dac15e2b8e61b4bc4e4e53a06d4da73dc5","bytes":4561},"original07":{"blob":"8002ba0c8288abf5190cf7c553a697c5e81596e6","sha256":"30d4a91547849cbe7415b9109a9f0598470c06eee57628ba4f80ba0be6b7afae","bytes":11120}}
ROOT_GROUPS={"original09_twelve":{"generation":"09","group":"twelve","source":"494544222c52436cc6e3de58b6b46ab6e13022b9","run":51754131526,"inputs":316,"records":18,"manifest":669,"complete":1,"endpoints":1,"blocked":22,"admission":"original09"},"original07_corridor":{"generation":"07","group":"corridor","source":"64c2deaf40b2348c0e31b258d32e9e9097e13b1f","run":51754068308,"inputs":318,"records":18,"manifest":661,"complete":1,"endpoints":3,"blocked":10,"admission":"original07"},"original07_thirteen":{"generation":"07","group":"thirteen","source":"64c2deaf40b2348c0e31b258d32e9e9097e13b1f","run":51754068308,"inputs":318,"records":29,"manifest":667,"complete":2,"endpoints":5,"blocked":6,"admission":"original07"}}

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
             "User-Agent":"p196-exact-accepted318-to322-data-hydration"}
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

def verify_original_group(packet,manifest,cache,group,admissions,old,new):
    fixed=ROOT_GROUPS[group]
    g=packet["groups"][group]
    assert g==manifest["groups"][group]
    records=g["original_record_pins"]
    assert len(records)==g["record_count"]==fixed["records"]
    raw={path:evidence_pin(cache,pin) for path,pin in records.items()}
    for path in records:
        safe(path)
    def original(path):
        return json.loads(raw[path])
    compact=g["compact_metadata"]
    assert compact["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert compact["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert compact["group"]==fixed["group"] and compact["source_commit"]==fixed["source"]
    assert compact["run_id"]==str(fixed["run"]) and compact["run_attempt"]=="1"
    assert compact["accepted_input_count"]==fixed["inputs"]
    assert compact["accepted_dependency_payloads_embedded"] is False
    assert compact["acceptance_claimed"] is False
    assert compact["original_master_was_not_rewritten"] is True
    assert compact["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert compact["unaccepted_object_inventory"]=={}
    review=json.loads(evidence_pin(cache,g["independent_review"]))
    assert review["schema"]==g["review_schema"] and review["status"]==g["review_status"]
    assert review["portable_prefix"]==g["portable_prefix"]
    assert review["unresolved_findings"]==[]
    bindings=review["decoded_member_bindings"]
    assert len(bindings)==len(records) and len({x["path"] for x in bindings})==len(records)
    assert {x["path"] for x in bindings}==set(records)
    for item in bindings:
        body=raw[item["path"]]
        assert digest(body)==item["sha256"] and len(body)==item["bytes"]
        assert git_blob(body)==item.get("git_blob",item.get("computed_git_blob"))
    master=original("context/original-master.json")
    plan=original("context/runtime-plan.json")
    registry=original("context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json")
    artifact=original("context/original-artifact-files.json")
    driver=original("context/driver-result.json")
    assert master["schema"]=="p196.registry-gate.actual.v1"
    assert master["status"]==compact["original_master_status"]=="failed"
    assert master["group"]==plan["group"]==driver["group"]==fixed["group"]
    assert master["accepted_input_count"]==fixed["inputs"]
    assert g["original_input_count"]==fixed["inputs"] and g["original_input_file_count"]==2*fixed["inputs"]
    assert master["all_preflight_inputs_verified"] is True
    assert master["all"+str(fixed["inputs"])+"_inputs_bound_to_root_registry"] is True
    assert master["all"+str(2*fixed["inputs"])+"_readonly_inputs_verified"] is True
    assert master["existing_modules_recompiled"] is False and master["existing_modules_replayed"] is False
    assert master["census_or_solver_invocations"]==0 and master["p196_status"]=="UNRESOLVED"
    assert driver["schema"]=="p196.hosted-registry-continuation"+fixed["generation"]+".original-process-result.v1"
    assert driver["returncode"]==compact["original_process_returncode"]==1
    assert driver["source_commit"]==fixed["source"] and driver["gate_invocation_count"]==1
    assert driver["old_native_attempt_reinvoked"] is False
    assert driver["original_master_sha256"]==digest(raw["context/original-master.json"])
    assert driver["source_plan_sha256"]==master["source_plan_sha256"]==compact["source_plan_sha256"]==digest(raw["context/runtime-plan.json"])
    assert master["registry_sha256"]==plan["registry_sha256"]==digest(raw["context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json"])
    assert driver["controller_sha256"]==master["controller_sha256"]==plan["controller_sha256"]==digest(raw["context/runtime-controls/strict_registry_gate.py"])
    assert master["strict_utility_sha256"]==plan["utility_sha256"]==digest(raw["context/runtime-controls/utility.py"])
    assert plan["utility_sha256"]=="3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
    for key,wanted in (("compiler_sha256","92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"),
        ("checker_sha256","4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"),
        ("checker_commit","e11f65c651edd58d68ba260015d2bfde5102cd7f")):
        assert master[key]==plan[key]==wanted
    assert master["strict_limits"]==plan["strict_limits"]=={
        "cpu_seconds":1200,"wall_seconds":1210,"address_space_bytes":8589934592,
        "threads":1,"min_free_output_bytes":67108864}
    inputs,input_members=registry_members(registry,fixed["inputs"])
    assert len(plan["modules"])==fixed["inputs"] and set(plan["modules"])==set(inputs)
    assert all(old.get(name)==record for name,record in inputs.items())
    assert len(artifact)==fixed["manifest"]==g["artifact_manifest_count"]
    for path,wanted in artifact.items():
        safe(path)
        assert re.fullmatch(r"[0-9a-f]{64}",wanted)
    for rel,(name,kind,wanted) in input_members.items():
        planned=plan["modules"][name]
        assert planned[kind]==rel and planned[kind+"_sha256"]==wanted
        assert artifact["payload/"+rel]==wanted
        assert "gate/payload/"+rel not in raw
    for path,body in raw.items():
        if path.startswith("gate/"):
            assert artifact[path[5:]]==digest(body)
    assert artifact["strict-object-verification.json"]==digest(raw["context/original-master.json"])
    order=plan["target_order"]
    completed=order[:fixed["complete"]]
    assert master["target_order"]==order
    assert master["completed_targets"]==compact["original_completed_targets"]==compact["captured_complete_targets"]==completed
    assert master["blocked_targets"]==compact["original_blocked_targets"]==order[fixed["complete"]+1:]
    assert len(master["blocked_targets"])==fixed["blocked"]
    assert len(compact["captured_complete_pairs"])==fixed["complete"]
    absolute="/home/runner/work/_temp/p196-hosted-registry-continuation"+fixed["generation"]+"/"
    assert plan["output_path"]=="outputs/hosted_registry_continuation"+fixed["generation"]+"_"+fixed["group"]+"_attempt01"
    output=absolute+plan["output_path"]
    admission=admissions[fixed["admission"]]
    admitted_pairs=([admission["added_pair"]] if fixed["admission"]=="original09"
                    else [p for p in admission["added_pairs"] if p["group"]==fixed["group"]])
    assert [p["module"] for p in admitted_pairs]==completed
    if fixed["admission"]=="original09":
        assert admission["original"]["prefix"]==g["portable_prefix"]
        assert admission["independent_prefix_review"]==g["independent_review"]
    else:
        prefix=admission["prefixes"][fixed["group"]]
        assert {k:prefix[k] for k in ("blob","sha256","bytes")}==g["portable_prefix"]
        assert prefix["review"]==g["independent_review"]
    endpoint_count=0
    for index,name in enumerate(completed):
        target=original("gate/target-"+str(index)+".json")
        planned=plan["targets"][name]
        captured=compact["captured_complete_pairs"][index]
        admitted=admitted_pairs[index]
        assert target==master["targets"][name]
        assert target["module"]==captured["module"]==name
        assert target["status"]=="passed" and target["stage"]=="complete"
        assert captured["index"]==index
        assert target["endpoints"]==planned["endpoints"]==captured["endpoints"]==admitted["endpoints"]
        endpoint_count+=len(target["endpoints"])
        assert target["completed_predecessors"]==completed[:index]
        assert target["predecessor_objects"]=={n:new[n]["object_sha256"] for n in completed[:index]}
        receipt_hash=digest(raw["gate/target-"+str(index)+".json"])
        assert receipt_hash==captured["receipt_sha256"]
        assert receipt_hash==admitted.get("receipt_sha256",admitted.get("receipt",{}).get("sha256"))
        for kind in ("source","object"):
            path="gate/payload/"+planned[kind]
            body=raw[path]
            assert digest(body)==new[name][kind+"_sha256"]==target[kind+"_sha256"]==captured[kind+"_sha256"]==admitted[kind]["sha256"]
            assert len(body)==admitted[kind]["bytes"]
            assert target[kind]==output+"/payload/"+planned[kind]
            member=packet["files"][planned[kind]]
            assert member["origin_group"]==group and member["original_record_path"]==path
            assert member["sha256"]==digest(body) and member["bytes"]==len(body)
            assert member["computed_git_blob_identity"]==git_blob(body)
        source=raw["gate/payload/"+planned["source"]]
        assert git_blob(source)==planned["source_blob"] and len(source)==planned["source_bytes"]
        assert digest(source)==planned["source_sha256"]
        assert re.findall(r"^import\s+(\S+)\s*$",source.decode("utf-8"),re.M)==planned["imports"]
        assert "namespace "+name.removeprefix("P196.") in source.decode("utf-8").splitlines()
        printed=re.findall(r"^#print axioms\s+(\S+)\s*$",source.decode("utf-8"),re.M)
        assert [name.removeprefix("P196.")+"."+e for e in printed]==target["endpoints"]
        for source_review in planned["source_reviews"]:
            body=raw["context/runtime-controls/"+source_review["control_path"]]
            assert digest(body)==source_review["sha256"] and len(body)==source_review["bytes"]
            assert git_blob(body)==source_review["blob"]
        for flag in ("object_unchanged_after_replay","source_unchanged","object_unchanged","strict_object_and_replayed_object_identical"):
            assert target[flag] is True
        assert target["axioms"]==captured["axioms"]==admitted["axioms"]
        assert set(target["axioms"])==set(target["endpoints"])
        for field,stem in (("build","strict-build-"),("replay","official-same-object-replay-"),
                           ("endpoint_audit","audit-imported-endpoints-")):
            sn=stem+str(index)
            stage=original("gate/"+sn+".json")
            assert stage==target[field]
            assert [a for a in master["actions"] if a.get("name")==sn]==[stage]
            assert stage["name"]==sn and stage["status"]=="passed"
            assert stage["exit_code"]==0 and stage["wall_timeout"] is False
            assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
            assert stage["address_space_limit_bytes"]==8589934592
            assert stage["cpu_affinity"]==[0] and stage["LEAN_NUM_THREADS"]=="1"
            assert stage["cwd"]==output+"/payload/sources" and stage["LEAN_PATH"]==output+"/payload/lib"
            assert stage["log"]==output+"/"+sn+".log"
            assert stage["log_sha256"]==digest(raw["gate/"+sn+".log"])
            cs=[s for s in captured["stages"] if s["name"]==sn]
            assert len(cs)==1 and cs[0]["exit_code"]==0
            assert cs[0]["receipt_sha256"]==digest(raw["gate/"+sn+".json"])
            assert cs[0]["log_sha256"]==stage["log_sha256"]
            if fixed["admission"]=="original07":
                rs=[s for s in admitted["stages"] if s["name"]==stem[:-1]]
                assert len(rs)==1 and rs[0]["exit_code"]==0
                assert rs[0]["receipt_sha256"]==cs[0]["receipt_sha256"]
                assert rs[0]["log_sha256"]==cs[0]["log_sha256"]
            if field=="replay":
                assert stage["command"]==[absolute+plan["checker_path"],name]
            elif field=="build":
                assert stage["command"]==[absolute+plan["compiler_path"],"-j1","-DwarningAsError=true","-o",target["object"],target["source"]]
            else:
                assert stage["command"]==[absolute+plan["compiler_path"],"-j1","-DwarningAsError=true",output+"/AuditTarget"+str(index)+".lean"]
        audit=("import "+name+"\n"+"".join("#print axioms "+e+"\n" for e in target["endpoints"])).encode()
        assert raw["gate/AuditTarget"+str(index)+".lean"]==audit
        assert digest(audit)==target["audit_source_sha256"]
        for field,stem in (("build_axioms","strict-build-"),("axioms","audit-imported-endpoints-")):
            log=raw["gate/"+stem+str(index)+".log"].decode("utf-8")
            matches=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
            assert [m[0] for m in matches]==target["endpoints"]
            axioms={e:[a.strip() for a in terms.split(",") if a.strip()] for e,terms in matches}
            assert all(set(a)<=set(("propext","Classical.choice","Quot.sound")) for a in axioms.values())
            assert axioms==target[field]==admitted["axioms"]
    assert endpoint_count==fixed["endpoints"]==compact["captured_endpoint_count"]
    assert set(master["targets"])==set(order[:fixed["complete"]+1])
    failed=master["targets"][order[fixed["complete"]]]
    assert failed["module"]==g["failed_target"]==order[fixed["complete"]]
    assert failed["source_sha256"]==plan["targets"][failed["module"]]["source_sha256"]
    assert failed["status"]=="failed" and failed["stage"]=="strict_compile"
    assert failed["build"]["exit_code"]==g["failed_compile_exit_code"]==1
    assert failed["build"]["wall_timeout"] is False
    assert failed["build"]["log_sha256"]==g["failed_compile_log_sha256"]
    assert "replay" not in failed and "endpoint_audit" not in failed
    assert [a for a in master["actions"] if a["name"]==failed["build"]["name"]]==[failed["build"]]
    expected_actions=[stem+str(i) for i in range(fixed["complete"])
        for stem in ("strict-build-","official-same-object-replay-","audit-imported-endpoints-")]
    assert [a["name"] for a in master["actions"]]==expected_actions+["strict-build-"+str(fixed["complete"])]
    # Failed compiler diagnostics are preserved by their actual master hash only;
    # the complete-prefix compact does not embed the failed raw log.
    assert g["failed_log_raw_bytes_embedded"] is False
    assert g["old_input_raw_bytes_embedded"] is False
    expected_objects=sorted(["payload/"+p["object"] for p in plan["modules"].values()]+
                            ["payload/"+plan["targets"][n]["object"] for n in completed])
    assert sorted(p for p in artifact if p.endswith(".olean"))==expected_objects
    assert len(expected_objects)==fixed["inputs"]+fixed["complete"]
    return set(completed)

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify the exact318 base, add eight fresh files, then verify all644."""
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
    assert manifest["schema"]=="p196.accepted318-to322.exact-hydration-delta-manifest.v1"
    assert manifest["repository"]==REPOSITORY
    assert manifest["snapshot"]["registry"]["blob"]==CHECKPOINT_REGISTRY_BLOB
    assert manifest["snapshot"]["registry"]["sha256"]==NEW_REGISTRY_SHA
    assert manifest["snapshot"]["admissions"]==ROOT_ADMISSION_PINS
    assert manifest["snapshot"]["accepted_pairs"]==322
    base=manifest["base"]
    assert base["unchanged"] is True and base["raw_member_bytes"]==BASE_RAW_BYTES
    assert base["accepted_pairs"]==318 and base["members"]==636
    assert base["prior_layers_rewritten"] is False
    assert base["original299_bundle_manifest"]["sha256"]=="13fe015544347d0551a2d44fcfcee874b1351982f721227cb9c55a1e44cbd772"
    assert base["delta11_manifest"]["sha256"]=="adc297f6455ab9b2a7d727c7d86e187124d1658f3db1795c85a30c506cde74e7"
    assert base["delta2_310_312_manifest"]["sha256"]=="52dad93386493d9c1fd9f2a45add589943485fa47162c5fabb94892a9a40a734"
    assert base["delta4_312_316_manifest"]["sha256"]=="813858f4682fd87ac78f64d053f4c838b9aed7b6a5b80b012ecfc5a81f177bf3"
    assert base["delta2_316_318_manifest"]["sha256"]=="b3769bf98748dfc5a6c2ff3983e0cfaffb30bbc368e71ce8f33abb592b139efb"
    oldb=read_control(old_registry_path,OLD_REGISTRY_SHA)
    newb=read_control(new_registry_path,NEW_REGISTRY_SHA)
    old,old_expected=registry_members(json.loads(oldb),318)
    new,new_expected=registry_members(json.loads(newb),322)
    assert all(new.get(name)==record for name,record in old.items())
    assert [name for name in new if name in old]==list(old)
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
    assert bundle["schema"]=="p196.accepted318-to322.exact-readonly-delta-bundle.v1"
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    assert bundle["added_pairs"]==4 and bundle["member_count"]==8
    assert bundle["raw_member_bytes"]==ADDED_RAW_BYTES and bundle["total_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert bundle["full_bundle_standalone_git_publication_claimed"] is False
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
    assert packet["base"]==base and packet["repository"]==REPOSITORY
    assert packet["added_pair_count"]==4 and packet["member_count"]==8
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES and packet["total_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert packet["proof_invocations"]==packet["accepted_proof_rebuilds"]==0
    assert packet["hydration_invoked"] is False
    assert packet["later_admissions_included"] is False and packet["old_bundles_changed"] is False
    assert packet["original_root_receipt_bodies_included"] is True
    assert packet["original_root_receipts_reconstructed"] is False
    assert packet["standalone_object_git_publication_claimed"] is False
    assert packet["original_full_compact_json_bytes_embedded"] is False
    assert packet["original_compact_record_bytes_preserved"] is True
    assert packet["original09_input_scope"]==316 and packet["original07_input_scope"]==318
    assert packet["current_restoration_base"]==318 and packet["intermediate319_order_preserved"] is True
    evidence=packet["evidence_records"]
    assert len(evidence)==packet["evidence_record_count"]==EVIDENCE_RECORD_COUNT
    assert manifest["evidence"]["unique_record_count"]==EVIDENCE_RECORD_COUNT
    cache={}
    for wanted,record in evidence.items():
        assert re.fullmatch(r"[0-9a-f]{64}",wanted) and record["sha256"]==wanted
        cache[wanted]=bounded_decode(record)
    assert sum(map(len,cache.values()))==packet["evidence_raw_bytes"]==EVIDENCE_RAW_BYTES
    assert manifest["evidence"]["raw_bytes"]==EVIDENCE_RAW_BYTES
    for label,body,wanted,count in (("old_registry",oldb,OLD_REGISTRY_SHA,318),("new_registry",newb,NEW_REGISTRY_SHA,322)):
        item=packet[label]
        assert item==manifest[label] and item["sha256"]==wanted and item["count"]==count
        assert evidence_pin(cache,item)==body
    intermediate=packet["intermediate_registry"]
    assert intermediate==manifest["intermediate_registry"]
    assert intermediate["sha256"]==INTERMEDIATE_REGISTRY_SHA and intermediate["count"]==319
    mid,mid_expected=registry_members(json.loads(evidence_pin(cache,intermediate)),319)
    assert all(mid.get(name)==record for name,record in old.items())
    assert all(new.get(name)==record for name,record in mid.items())
    assert [name for name in mid if name in old]==list(old)
    assert [name for name in new if name in mid]==list(mid)
    assert packet["root_admissions"]==manifest["root_admissions"]==ROOT_ADMISSION_PINS
    admissions={key:json.loads(evidence_pin(cache,pin)) for key,pin in ROOT_ADMISSION_PINS.items()}
    for key,before,after,prior,successor,status in (
        ("original09",318,319,"old_registry","intermediate_registry","ROOT_ACCEPTED_EXACT_ORIGINAL_COMPLETE_PAIR"),
        ("original07",319,322,"intermediate_registry","new_registry","ROOT_ACCEPTED_THREE_EXACT_ORIGINAL_COMPLETE_PAIRS")):
        admission=admissions[key]
        assert admission["schema"]=="p196."+key+".root-admission"+str(after)+".v1"
        assert admission["status"]==status and admission["accepted_pairs_after"]==after
        assert admission["prior_registry"]=={k:packet[prior][k] for k in ("blob","sha256","bytes")}
        assert admission["new_registry"]=={k:packet[successor][k] for k in ("blob","sha256","bytes")}
        assert admission["previous_pairs_unchanged"]==before and admission["previous_pair_relative_order_unchanged"] is True
        assert admission["failed_and_blocked_sources_admitted"]==0
        assert admission["accepted_proofs_recompiled_or_replayed_by_admission"]==0
        assert admission["P196_status"]=="UNRESOLVED"
    a09=admissions["original09"];a07=admissions["original07"]
    assert a09["original"]["source_commit"]==ROOT_GROUPS["original09_twelve"]["source"]
    assert a09["original"]["run_id"]==51754131526 and a09["original"]["attempt"]==1
    assert a09["original"]["completed"]==1 and a09["original"]["failed"]==1 and a09["original"]["blocked"]==22
    assert a07["original"]["source_commit"]==ROOT_GROUPS["original07_corridor"]["source"]
    assert a07["original"]["run_id"]==51754068308 and a07["original"]["attempt"]==1
    assert a07["original"]["completed"]==3 and a07["original"]["failed"]==3 and a07["original"]["blocked"]==20
    assert a07["original"]["terminal_index"]==packet["terminal_index07"]==manifest["terminal_index07"]
    terminal=json.loads(evidence_pin(cache,packet["terminal_index07"]))
    assert isinstance(terminal,dict)
    assert len(a07["added_pairs"])==3
    admitted_names=[a09["added_pair"]["module"]]+[p["module"] for p in a07["added_pairs"]]
    assert len(set(admitted_names))==4 and set(admitted_names)==added
    assert set(mid)-set(old)=={a09["added_pair"]["module"]}
    assert [n for n in new if n in added]==admitted_names
    assert packet["pairs"]==manifest["pairs"]==[new[n] for n in admitted_names]
    assert set(packet["groups"])==set(manifest["groups"])==set(ROOT_GROUPS)
    accepted=set()
    for group in ROOT_GROUPS:
        names=verify_original_group(packet,manifest,cache,group,admissions,old,new)
        assert names<=added and accepted.isdisjoint(names)
        accepted.update(names)
    assert accepted==added
    files=packet["files"]
    assert len(files)==8 and set(files)==set(delta_expected)==set(manifest["member_bindings"])
    decoded={};added_total=0
    for rel,(name,kind,wanted) in sorted(delta_expected.items()):
        record=files[rel]
        assert record["module"]==name and record["kind"]==kind
        assert record["sha256"]==wanted and record["mode"]==0o444
        assert record==manifest["member_bindings"][rel]
        assert record["standalone_object_git_publication_claimed"] is False
        body=evidence_pin(cache,record)
        assert git_blob(body)==record["computed_git_blob_identity"]
        if kind=="source":
            assert git_blob(body)==record["source_blob"]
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
    assert len(members)==644 and total==TOTAL_RAW_BYTES
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    result={"schema":"p196.accepted318-to322.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED322_INPUT_BYTES_RESTORED",
            "checkpoint_registry_blob":CHECKPOINT_REGISTRY_BLOB,"manifest_sha256":MANIFEST_SHA,
            "bundle_sha256":BUNDLE_SHA,"old_registry_sha256":OLD_REGISTRY_SHA,
            "intermediate_registry_sha256":INTERMEDIATE_REGISTRY_SHA,
            "new_registry_sha256":NEW_REGISTRY_SHA,"accepted_pairs":322,
            "added_pairs":4,"members":644,"member_bindings":members,
            "raw_member_bytes":total,"added_raw_member_bytes":added_total,
            "base_raw_member_bytes":old_total,"fetched_parts":fetched,
            "old318_bytes_modes_inodes_unchanged":True,
            "intermediate319_relative_order_preserved":True,
            "original09_input_pairs":316,"original07_input_pairs":318,
            "materialization":"eight_fresh_readonly_files_added_to_exact_318",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_interruption_statuses_changed":False,
            "original_root_receipts_reconstructed":False,
            "later_results_included":False}
    with receipt_path.open("x") as output:
        json.dump(result,output,indent=2);output.write("\n")
    return result
