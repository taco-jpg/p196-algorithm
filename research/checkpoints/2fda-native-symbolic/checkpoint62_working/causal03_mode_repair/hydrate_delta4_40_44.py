#!/usr/bin/env python3
"""Restore four root-admitted original causal pairs after the unchanged minimal40 layer."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, shutil, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
MANIFEST_SHA="f1e52e10c130082a8541cb2c7f00c9f1eb3c8b7e2dc6484c2da4fe33dcb34278"
MANIFEST_BLOB="ebe869b25d90cb021c7c0865730d5d7586c4cdca"
MANIFEST_BYTES=64472
OLD_REGISTRY_SHA="6f0df112bd4447c797149771c6baea878fc4abee8532cebe91427f1f9eda83dd"
OLD_REGISTRY_BYTES=15968
NEW_REGISTRY_SHA="12bd70267e0db73e5c5e87710dbf2a8dfb01cde032a4952c9c83d67bf6ea2755"
NEW_REGISTRY_BYTES=18487
OLD_RAW_MEMBER_BYTES=35100836
ADDED_RAW_MEMBER_BYTES=1664815
RAW_MEMBER_BYTES=36765651
PACKET_BYTES=1189132
MAX_FETCH_BYTES=2*1024**2
MAX_RECORD_BYTES=2*1024**2
MAX_DECODED_BYTES=3*1024**2
MIN_FREE_BYTES=64*1024**2
ORIGINAL_ROOT="/home/runner/work/_temp/p196-hosted-causal-leaves02"
ORIGINAL_SOURCE="cf1476fe52b18826e05ea3c30cb21c4c3989b156"
ORIGINAL_RUN=51787299067
GROUPS=("boundary","concrete","three_past","aligned")
ALLOWED_AXIOMS={"propext","Classical.choice","Quot.sound"}

def digest(body):
    return hashlib.sha256(body).hexdigest()

def git_blob(body):
    return hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()

def safe(name):
    p=PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts and "\\" not in name
    assert p.as_posix()==name
    return p

def identity(st):
    return (st.st_dev,st.st_ino,st.st_size,stat.S_IMODE(st.st_mode),
            st.st_nlink,st.st_mtime_ns,st.st_ctime_ns)

def git_identity(pin):
    values=[pin[k] for k in ("blob","git_blob_sha1_computed","computed_git_blob") if k in pin]
    assert values and len(set(values))==1
    assert re.fullmatch(r"[0-9a-f]{40}",values[0])
    return values[0]

def check_pin(body,pin):
    assert type(pin["bytes"]) is int and pin["bytes"]>=0
    assert re.fullmatch(r"[0-9a-f]{64}",pin["sha256"])
    assert len(body)==pin["bytes"] and digest(body)==pin["sha256"]
    assert git_blob(body)==git_identity(pin)
    return body

def read_regular(path,maximum):
    path=Path(path).absolute()
    assert path==path.resolve(strict=True) and not path.is_symlink()
    initial=path.lstat()
    assert stat.S_ISREG(initial.st_mode) and initial.st_size<=maximum
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW)
    with os.fdopen(fd,"rb") as stream:
        before=os.fstat(stream.fileno())
        assert identity(before)==identity(initial)
        body=stream.read(maximum+1)
        after=os.fstat(stream.fileno())
    assert len(body)==initial.st_size and len(body)<=maximum
    assert identity(after)==identity(initial)==identity(path.lstat())
    return body,identity(initial)

def read_control(path,wanted,maximum):
    body,stamp=read_regular(path,maximum)
    assert digest(body)==wanted
    return body,stamp

def fetch_blob(pin):
    blob=git_identity(pin)
    assert type(pin["bytes"]) is int and 0<pin["bytes"]<=MAX_FETCH_BYTES
    url="https://api.github.com/repos/"+REPOSITORY+"/git/blobs/"+blob
    headers={"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
             "User-Agent":"p196-original-causal-dependencies40-data-hydration"}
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
    assert value["sha"]==blob and value["size"]==pin["bytes"]
    assert value["encoding"]=="base64"
    body=base64.b64decode("".join(value["content"].split()),validate=True)
    return check_pin(body,pin)

def bounded_decode(record,encoding):
    assert record["encoding"]==encoding
    assert type(record["bytes"]) is int and 0<=record["bytes"]<=MAX_RECORD_BYTES
    assert len(record["data"])<=2*PACKET_BYTES
    encoded=base64.b64decode(record["data"],validate=True)
    stream=zlib.decompressobj()
    body=stream.decompress(encoded,record["bytes"]+1)
    assert stream.eof and not stream.unconsumed_tail and not stream.unused_data
    assert len(body)==record["bytes"] and digest(body)==record["sha256"]
    if any(k in record for k in ("blob","git_blob_sha1_computed","computed_git_blob")):
        check_pin(body,record)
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

def fresh_path(path):
    path=Path(path).absolute()
    assert path.parent.is_dir() and path.parent==path.parent.resolve(strict=True)
    assert not path.exists() and not path.is_symlink()
    return path

def exclusive_write(path,body):
    assert not path.exists() and not path.is_symlink()
    assert path.parent==path.parent.resolve(strict=True)
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as stream:
        first=os.fstat(stream.fileno())
        assert stat.S_ISREG(first.st_mode) and first.st_nlink==1
        assert stream.write(body)==len(body)
        stream.flush()
        os.fsync(stream.fileno())
        os.fchmod(stream.fileno(),0o444)
    readback,stamp=read_regular(path,len(body))
    assert readback==body and stamp[3]==0o444 and stamp[4]==1
    return stamp

def json_bytes(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode("utf-8")

def matching_pin(left,right):
    assert left["bytes"]==right["bytes"] and left["sha256"]==right["sha256"]
    assert git_identity(left)==git_identity(right)

def context_body(bundle,key,pin):
    entry=bundle["context"][key]
    assert entry["encoding"]=="utf-8"
    matching_pin(entry["pin"],pin)
    return check_pin(entry["text"].encode("utf-8"),pin)

def parse_axioms(body,endpoints):
    text=body.decode("utf-8")
    pattern=re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",re.S)
    matches=list(pattern.finditer(text))
    assert [m.group(1) for m in matches]==endpoints
    assert not pattern.sub("",text).strip()
    result={}
    for match in matches:
        values=[item.strip() for item in match.group(2).split(",") if item.strip()]
        assert len(values)==len(set(values)) and set(values)<=ALLOWED_AXIOMS
        result[match.group(1)]=values
    return result

def validate_original_group(group,compact,decoded,admitted,old_registry,old_raw,manifest):
    module=admitted["module"]
    plan_raw=decoded["context/runtime-plan.json"]
    plan=json.loads(plan_raw)
    master_raw=decoded["context/original-master.json"]
    master=json.loads(master_raw)
    driver=json.loads(decoded["context/driver-result.json"])
    artifact=json.loads(decoded["context/original-artifact-files.json"])
    target=json.loads(decoded[admitted["receipt"]["path"]])
    original_status="failed" if group=="boundary" else "passed"
    original_returncode=1 if group=="boundary" else 0
    assert compact["schema"]=="p196.hosted-registry-recovery.complete-prefix-capture.v1"
    assert compact["status"]=="DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE"
    assert compact["group"]==group and compact["source_commit"]==ORIGINAL_SOURCE
    assert str(compact["run_id"])==str(ORIGINAL_RUN) and str(compact["run_attempt"])=="1"
    assert compact["accepted_input_count"]==40
    assert compact["accepted_dependency_payloads_embedded"] is False
    assert compact["acceptance_claimed"] is False
    assert compact["original_master_was_not_rewritten"] is True
    assert compact["terminal_or_missing_outcomes_were_not_synthesized"] is True
    assert compact["original_master_status"]==master["status"]==original_status
    assert compact["original_process_returncode"]==driver["returncode"]==original_returncode
    assert compact["original_completed_targets"]==master["completed_targets"]==[module]
    assert compact["captured_complete_targets"]==[module]
    assert len(compact["captured_complete_pairs"])==1
    captured=compact["captured_complete_pairs"][0]
    assert captured["module"]==module and captured["index"]==0
    assert captured["source_path"]==admitted["source"]["path"]
    assert captured["object_path"]==admitted["object"]["path"]
    assert captured["receipt_path"]==admitted["receipt"]["path"]
    assert captured["source_sha256"]==admitted["source"]["sha256"]
    assert captured["object_sha256"]==admitted["object"]["sha256"]
    assert captured["receipt_sha256"]==admitted["receipt"]["sha256"]
    assert captured["endpoints"]==admitted["endpoints"]
    assert captured["axioms"]==admitted["axioms"]
    assert compact["captured_endpoint_count"]==len(admitted["endpoints"])
    assert decoded["context/runtime-controls/ACCEPTED_PAIR_REGISTRY.json"]==old_raw
    assert plan["registry_sha256"]==OLD_REGISTRY_SHA
    assert plan["input_pair_count"]==40 and plan["input_member_count"]==80
    assert plan["input_raw_bytes"]==OLD_RAW_MEMBER_BYTES
    assert len(plan["modules"])==40
    for row in old_registry["pairs"]:
        name=row["module"];old=plan["modules"][name]
        assert old["source_sha256"]==row["source_sha256"]
        assert old["object_sha256"]==row["object_sha256"]
    for member in manifest["members"][:80]:
        row=plan["modules"][member["module"]];kind=member["kind"]
        assert row[kind]==member["path"] and row[kind+"_bytes"]==member["bytes"]
        assert row[kind+"_sha256"]==member["sha256"]
        assert artifact["payload/"+member["path"]]==member["sha256"]
    assert digest(plan_raw)==compact["source_plan_sha256"]==master["source_plan_sha256"]
    assert driver["source_plan_sha256"]==master["source_plan_sha256"]
    assert driver["source_commit"]==ORIGINAL_SOURCE and driver["group"]==group
    assert driver["gate_invocation_count"]==1 and driver["old_native_attempt_reinvoked"] is False
    assert driver["original_master_sha256"]==digest(master_raw)
    assert artifact["strict-object-verification.json"]==digest(master_raw)
    assert master["accepted_input_count"]==40 and master["registry_sha256"]==OLD_REGISTRY_SHA
    assert master["controller_sha256"]==driver["controller_sha256"]==plan["controller_sha256"]
    assert digest(decoded["context/runtime-controls/strict_registry_gate.py"])==plan["controller_sha256"]
    assert digest(decoded["context/runtime-controls/utility.py"])==plan["utility_sha256"]
    assert master["strict_utility_sha256"]==plan["utility_sha256"]
    assert master["strict_limits"]==plan["strict_limits"]=={
        "cpu_seconds":1200,"wall_seconds":1210,"address_space_bytes":8589934592,
        "threads":1,"min_free_output_bytes":67108864}
    assert master["targets"][module]==target
    assert target["status"]=="passed" and target["stage"]=="complete"
    assert target["module"]==module and target["completed_predecessors"]==[]
    assert target["predecessor_objects"]=={}
    assert target["source_sha256"]==admitted["source"]["sha256"]
    assert target["object_sha256"]==admitted["object"]["sha256"]
    assert target["endpoints"]==admitted["endpoints"]
    assert target["axioms"]==target["build_axioms"]==admitted["axioms"]
    for field in ("source_unchanged","object_unchanged",
                  "strict_object_and_replayed_object_identical","object_unchanged_after_replay"):
        assert target[field] is True
    spec=plan["targets"][module]
    assert plan["target_order"][0]==module and spec["endpoints"]==admitted["endpoints"]
    assert spec["source_sha256"]==admitted["source"]["sha256"]
    assert spec["source_bytes"]==admitted["source"]["bytes"]
    assert spec["source_blob"]==git_identity(admitted["source"])
    source=decoded[admitted["source"]["path"]]
    imports=re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",source.decode("utf-8"),re.M)
    assert imports==spec["imports"] and all(x=="Std" or x in plan["modules"] for x in imports)
    prints=re.findall(r"^#print axioms\s+([A-Za-z0-9_.]+)\s*$",source.decode("utf-8"),re.M)
    assert re.search(r"^namespace\s+"+re.escape(module)+r"\s*$",source.decode("utf-8"),re.M)
    assert [name if name.startswith(module+".") else module+"."+name for name in prints]==admitted["endpoints"]
    assert target["source"]==ORIGINAL_ROOT+"/"+plan["output_path"]+"/payload/"+spec["source"]
    assert target["object"]==ORIGINAL_ROOT+"/"+plan["output_path"]+"/payload/"+spec["object"]
    output=ORIGINAL_ROOT+"/"+plan["output_path"]
    cwd=output+"/payload/sources"
    compiler=ORIGINAL_ROOT+"/"+plan["compiler_path"]
    checker=ORIGINAL_ROOT+"/"+plan["checker_path"]
    assert plan["compiler_path"]=="runtime/lean-4.19.0-linux/bin/lean"
    assert plan["checker_path"]=="runtime/lean4checker/.lake/build/bin/lean4checker"
    assert driver["command"]==["/usr/bin/python3",ORIGINAL_ROOT+"/controls/strict_registry_gate.py",group]
    expected_commands=(
        [compiler,"-j1","-DwarningAsError=true","-o",target["object"],target["source"]],
        [checker,module],
        [compiler,"-j1","-DwarningAsError=true",output+"/AuditTarget0.lean"])
    target_fields=("build","replay","endpoint_audit")
    expected_names=("strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0")
    assert len(admitted["stages"])==len(captured["stages"])==3
    for i,(stage_pin,field,command,name) in enumerate(zip(admitted["stages"],target_fields,expected_commands,expected_names)):
        assert stage_pin["name"]==name and stage_pin["exit_code"]==0
        stage=json.loads(decoded[stage_pin["receipt"]["path"]])
        log=decoded[stage_pin["log"]["path"]]
        assert stage==target[field]
        actions=[item for item in master["actions"] if item.get("name")==name]
        assert actions==[stage]
        assert stage["name"]==name and stage["command"]==command and stage["cwd"]==cwd
        assert stage["status"]=="passed" and stage["exit_code"]==0 and stage["wall_timeout"] is False
        assert stage["cpu_affinity"]==[0] and stage["LEAN_NUM_THREADS"]=="1"
        assert stage["cpu_limit_seconds"]==1200 and stage["wall_limit_seconds"]==1210
        assert stage["address_space_limit_bytes"]==8589934592
        assert stage["LEAN_PATH"]==output+"/payload/lib"
        assert stage["log"]==output+"/"+name+".log"
        assert stage["log_sha256"]==digest(log)==stage_pin["log"]["sha256"]
        assert captured["stages"][i]=={
            "name":name,"receipt_sha256":stage_pin["receipt"]["sha256"],
            "log_sha256":stage_pin["log"]["sha256"],"exit_code":0}
        if i==1:
            assert log==b""
        else:
            assert parse_axioms(log,admitted["endpoints"])==admitted["axioms"]
    audit=("import "+module+"\n"+"".join("#print axioms "+name+"\n" for name in admitted["endpoints"])).encode()
    assert decoded["gate/AuditTarget0.lean"]==audit
    assert target["audit_source_sha256"]==digest(audit)
    for path,body in decoded.items():
        if path.startswith("gate/"):
            assert artifact[path[5:]]==digest(body)
    for review in admitted["source_reviews"]:
        path="context/runtime-controls/"+review["control_path"]
        check_pin(decoded[path],review)
    return {"group":group,"module":module,"original_master_status":original_status,
            "original_process_returncode":original_returncode,"completed_targets":[module],
            "endpoints":admitted["endpoints"],"axioms":admitted["axioms"],
            "source_sha256":admitted["source"]["sha256"],
            "object_sha256":admitted["object"]["sha256"],
            "source_plan_sha256":digest(plan_raw),"original_master_sha256":digest(master_raw),
            "original_three_stages_bound_without_invocation":True}

def collect_bundle(manifest,old_registry,new_registry,old_raw,new_raw):
    packet_raw=fetch_blob(manifest["bundle"])
    assert len(packet_raw)==PACKET_BYTES
    packet=json.loads(packet_raw)
    assert packet["schema"]=="p196.causal-leaves03.delta4-original-bundle.v1"
    assert packet["status"]=="DATA_ONLY_EXISTING_ROOT_ADMISSIONS_NO_NEW_PROOF"
    assert packet["old_pairs"]==40 and packet["new_pairs"]==44 and packet["added_pairs"]==4
    assert packet["global_accepted_cap_count_unchanged"]==331
    assert packet["original_source_commit"]==ORIGINAL_SOURCE
    assert packet["original_run_id"]==ORIGINAL_RUN and packet["original_run_attempt"]==1
    assert context_body(packet,"old_registry",manifest["old_registry"])==old_raw
    assert context_body(packet,"new_registry",manifest["new_registry"])==new_raw
    root=json.loads(context_body(packet,"root_admission",manifest["root_admission"]))
    old_manifest=json.loads(context_body(
        packet,"unchanged_minimal40_manifest",manifest["unchanged_minimal40"]["manifest"]))
    assert root["status"]=="PASS_ADMIT_EXACTLY_FOUR_ORIGINAL_PAIRS_TEN_ENDPOINTS"
    assert root["source_commit"]==ORIGINAL_SOURCE
    assert root["original_run_id"]==ORIGINAL_RUN and root["original_run_attempt"]==1
    assert root["old_registry"]==manifest["old_registry"]
    assert root["result_registry"]==manifest["new_registry"]
    assert root["result_scope"]["causal_input_pairs"]==44
    assert root["result_scope"]["new_original_pairs"]==4
    assert root["result_scope"]["new_original_endpoints"]==10
    assert root["result_scope"]["cap_count_unchanged"]==331
    assert root["result_scope"]["cap_registry_unchanged"]==manifest["global_cap_registry"]
    assert old_registry["schema"]=="p196.causal-leaves01.original-dependency-registry.v1"
    assert old_registry["global_accepted_cap_count_unchanged"]==322
    assert new_registry["schema"]=="p196.causal-leaves03.verified-input-registry.v1"
    assert new_registry["global_accepted_cap_count_unchanged"]==331
    assert new_registry["historical_input_registry"]==manifest["old_registry"]
    assert new_registry["current_cap_registry"]==manifest["global_cap_registry"]
    assert new_registry["pairs"][:40]==old_registry["pairs"]
    assert new_registry["new_causal_completed_pairs"]==4
    assert new_registry["new_causal_printed_endpoints"]==10
    old_by,old_expected=registry_members(old_registry,40)
    new_by,expected=registry_members(new_registry,44)
    assert set(old_by)<set(new_by)
    assert old_manifest["schema"]=="p196.causal-leaves01.minimal40-restoration-manifest.v1"
    assert old_manifest["registry"]=={**manifest["old_registry"],"mode":0o444}
    assert old_manifest["input_pairs"]==40 and old_manifest["input_members"]==80
    assert old_manifest["input_raw_bytes"]==OLD_RAW_MEMBER_BYTES
    assert old_manifest["global_accepted_cap_count_unchanged"]==322
    pins={}
    rows=manifest["members"]
    assert len(rows)==88 and len(old_manifest["modules"])==40
    assert [row["module"] for row in old_manifest["modules"]]==list(old_by)
    for i,row in enumerate(old_manifest["modules"]):
        for offset,kind in enumerate(("source","object")):
            member=rows[2*i+offset]
            assert member["module"]==row["module"] and member["kind"]==kind
            assert member["path"]==row[kind+"_destination"] and member["origin"]=="unchanged_minimal40"
            matching_pin(member,row[kind])
    assert sum(row["bytes"] for row in rows[:80])==OLD_RAW_MEMBER_BYTES
    assert sum(row["bytes"] for row in rows[80:])==ADDED_RAW_MEMBER_BYTES
    for row in rows:
        rel=row["path"];safe(rel)
        assert rel not in pins and row["mode"]==0o444
        assert expected[rel]==(row["module"],row["kind"],row["sha256"])
        pins[rel]=row
    assert set(pins)==set(expected)
    assert [row["group"] for row in root["admitted"]]==list(GROUPS)
    assert [row["group"] for row in packet["original_compacts"]]==list(GROUPS)
    assert [row["group"] for row in manifest["original_compacts"]]==list(GROUPS)
    record_pins={(row["group"],row["path"]):row for row in manifest["raw_record_bindings"]}
    assert len(record_pins)==len(manifest["raw_record_bindings"])==76
    bodies={};observations=[];decoded_total=0;record_total=0
    for i,entry in enumerate(packet["original_compacts"]):
        group=entry["group"];row=root["admitted"][i];scope=manifest["original_compacts"][i]
        matching_pin(entry["pin"],scope)
        assert entry["encoding"]=="utf-8"
        compact_raw=check_pin(entry["text"].encode("utf-8"),scope)
        compact=json.loads(compact_raw)
        assert compact["original_master_status"]==scope["original_master_status"]
        originals={record["path"]:record for record in root["raw_records"][group]}
        assert len(originals)==len(root["raw_records"][group])==len(compact["files"])==19
        assert set(originals)==set(compact["files"])
        decoded={}
        for path,record in compact["files"].items():
            safe(path)
            body=bounded_decode(record,"zlib+base64")
            check_pin(body,originals[path])
            check_pin(body,record_pins[(group,path)])
            decoded[path]=body
            decoded_total+=len(body);record_total+=1
            assert decoded_total<=MAX_DECODED_BYTES
        assert new_registry["pairs"][40+i]["module"]==row["module"]
        for offset,kind in enumerate(("source","object")):
            member=rows[80+2*i+offset]
            assert member["module"]==row["module"] and member["group"]==group
            assert member["kind"]==kind and member["origin"]=="original_causal02_complete_triple"
            assert member["original_record_path"]==row[kind]["path"]
            assert row[kind]["path"]=="gate/payload/"+member["path"]
            assert new_registry["pairs"][40+i][kind+"_sha256"]==row[kind]["sha256"]
            matching_pin(member,row[kind])
            bodies[member["path"]]=check_pin(decoded[row[kind]["path"]],member)
        check_pin(decoded[row["receipt"]["path"]],row["receipt"])
        for stage in row["stages"]:
            check_pin(decoded[stage["receipt"]["path"]],stage["receipt"])
            check_pin(decoded[stage["log"]["path"]],stage["log"])
        observations.append(validate_original_group(
            group,compact,decoded,row,old_registry,old_raw,manifest))
    assert record_total==76 and decoded_total==2448773
    assert set(bodies)==set(expected)-set(old_expected) and len(bodies)==8
    assert sum(map(len,bodies.values()))==ADDED_RAW_MEMBER_BYTES
    assert sum(len(item["endpoints"]) for item in observations)==10
    return bodies,pins,old_expected,expected,observations

def input_inventory(root,expected,pins,count,total_bytes):
    assert root.is_dir() and root==root.resolve(strict=True) and not root.is_symlink()
    observed=set()
    for path in root.rglob("*"):
        st=path.lstat()
        assert not stat.S_ISLNK(st.st_mode)
        if stat.S_ISDIR(st.st_mode):
            continue
        assert stat.S_ISREG(st.st_mode)
        observed.add(path.relative_to(root).as_posix())
    assert observed==set(expected)==set(pins)
    bindings=[];identities={};inode_keys=set();total=0
    for rel,(module,kind,wanted) in sorted(expected.items()):
        body,stamp=read_regular(root/safe(rel),pins[rel]["bytes"])
        check_pin(body,pins[rel])
        assert digest(body)==wanted and stamp[3]==0o444 and stamp[4]==1
        assert stamp[:2] not in inode_keys
        inode_keys.add(stamp[:2]);identities[rel]=stamp;total+=len(body)
        bindings.append({"path":rel,"module":module,"kind":kind,"sha256":wanted,
                         "bytes":len(body),"mode":0o444,"computed_git_blob":git_blob(body)})
    assert len(bindings)==count and total==total_bytes
    return bindings,identities,total

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Add eight original readonly files; this function never invokes proof tools."""
    assert __debug__
    destination=Path(destination).absolute()
    assert destination.is_dir() and not destination.is_symlink()
    assert destination==destination.resolve(strict=True)
    root_before=destination.lstat()
    assert stat.S_ISDIR(root_before.st_mode)
    receipt_path=fresh_path(receipt_path)
    assert receipt_path!=destination and destination not in receipt_path.parents
    assert receipt_path not in destination.parents
    control_paths=[Path(path).absolute() for path in
                   (manifest_path,old_registry_path,new_registry_path)]
    assert len(set(control_paths))==3
    for path in control_paths:
        assert path!=receipt_path and path!=destination and destination not in path.parents
    control_specs=((MANIFEST_SHA,MANIFEST_BYTES),(OLD_REGISTRY_SHA,OLD_REGISTRY_BYTES),
                   (NEW_REGISTRY_SHA,NEW_REGISTRY_BYTES))
    controls=[read_control(path,wanted,size) for path,(wanted,size) in zip(control_paths,control_specs)]
    mb,old_raw,new_raw=[entry[0] for entry in controls]
    assert len(mb)==MANIFEST_BYTES and git_blob(mb)==MANIFEST_BLOB
    assert len(old_raw)==OLD_REGISTRY_BYTES and len(new_raw)==NEW_REGISTRY_BYTES
    manifest=json.loads(mb);old_registry=json.loads(old_raw);new_registry=json.loads(new_raw)
    assert manifest["schema"]=="p196.causal-leaves03.delta4-restoration-manifest.v1"
    assert manifest["status"]=="DATA_ONLY_FOUR_ORIGINAL_ROOT_ADMISSIONS_NO_PROOF_REBUILD"
    assert manifest["repository"]==REPOSITORY and manifest["toolchain"]=="leanprover/lean4:v4.19.0"
    assert manifest["old_pairs"]==40 and manifest["new_pairs"]==44 and manifest["added_pairs"]==4
    assert manifest["old_members"]==80 and manifest["new_members"]==88 and manifest["added_members"]==8
    assert manifest["old_raw_member_bytes"]==OLD_RAW_MEMBER_BYTES
    assert manifest["added_raw_member_bytes"]==ADDED_RAW_MEMBER_BYTES
    assert manifest["raw_member_bytes"]==RAW_MEMBER_BYTES
    assert manifest["global_accepted_cap_count_unchanged"]==331
    assert manifest["original_source_commit"]==ORIGINAL_SOURCE
    assert manifest["original_run_id"]==ORIGINAL_RUN and manifest["original_run_attempt"]==1
    assert manifest["unchanged_minimal40"]["helper_modified"] is False
    assert manifest["unchanged_minimal40"]["historical_global_cap_count_unchanged"]==322
    assert all(value is True for value in manifest["requirements"].values())
    check_pin(old_raw,manifest["old_registry"]);check_pin(new_raw,manifest["new_registry"])
    bodies,pins,old_expected,expected,observations=collect_bundle(
        manifest,old_registry,new_registry,old_raw,new_raw)
    old_pins={path:pins[path] for path in old_expected}
    old_bindings,old_stamps,old_total=input_inventory(
        destination,old_expected,old_pins,80,OLD_RAW_MEMBER_BYTES)
    assert old_total==OLD_RAW_MEMBER_BYTES
    assert set(bodies)==set(expected)-set(old_expected)
    for rel in bodies:
        path=destination/safe(rel)
        assert not path.exists() and not path.is_symlink()
    assert shutil.disk_usage(destination).free>=ADDED_RAW_MEMBER_BYTES+MIN_FREE_BYTES
    for path,(wanted,size),before in zip(control_paths,control_specs,controls):
        assert read_control(path,wanted,size)==before
    assert fresh_path(receipt_path)==receipt_path
    written={}
    for rel in sorted(bodies):
        path=destination/safe(rel)
        path.parent.mkdir(mode=0o700,parents=True,exist_ok=True)
        assert destination in path.parents and path.parent==path.parent.resolve(strict=True)
        written[rel]=exclusive_write(path,bodies[rel])
    bindings,after,total=input_inventory(destination,expected,pins,88,RAW_MEMBER_BYTES)
    assert {path:after[path] for path in old_expected}==old_stamps
    assert {path:after[path] for path in bodies}==written
    assert [row for row in bindings if row["path"] in old_expected]==old_bindings
    root_after=destination.lstat()
    assert (root_after.st_dev,root_after.st_ino,stat.S_IMODE(root_after.st_mode))==(
        root_before.st_dev,root_before.st_ino,stat.S_IMODE(root_before.st_mode))
    assert destination==destination.resolve(strict=True) and not destination.is_symlink()
    assert shutil.disk_usage(destination).free>=MIN_FREE_BYTES
    for path,(wanted,size),before in zip(control_paths,control_specs,controls):
        assert read_control(path,wanted,size)==before
    result={
        "schema":"p196.causal-leaves03.delta4-data-hydration-result.v1",
        "status":"EXACT_FOUR_ORIGINAL_ADMITTED_PAIRS_RESTORED_NO_PROOF_REBUILD",
        "dependency_pairs":44,"added_pairs":4,"members":bindings,"member_count":88,
        "raw_member_bytes":total,"added_raw_member_bytes":ADDED_RAW_MEMBER_BYTES,
        "global_accepted_cap_count_unchanged":331,
        "manifest_sha256":MANIFEST_SHA,"old_registry_sha256":OLD_REGISTRY_SHA,
        "new_registry_sha256":NEW_REGISTRY_SHA,"registry_sha256":NEW_REGISTRY_SHA,
        "root_admission":manifest["root_admission"],"bundle":manifest["bundle"],
        "unchanged_minimal40_helper":manifest["unchanged_minimal40"]["helper"],
        "historical_minimal40_global_cap_count":322,
        "original_source_commit":ORIGINAL_SOURCE,"original_run_id":ORIGINAL_RUN,"original_run_attempt":1,
        "original_compact_records_validated":76,"original_compact_raw_bytes_validated":2448773,
        "original_complete_triples":observations,
        "original_boundary_failed_master_preserved":True,
        "failed_past_prefix_and_unbounded_not_added":True,
        "old80_inode_mode_size_times_and_hashes_unchanged":True,
        "only_eight_fresh_distinct_readonly_regular_files_added":True,
        "all88_exact_inventory_readonly_and_hashes_verified":True,
        "input_controls_unchanged_before_after":True,
        "proof_invocations":0,"accepted_proof_rebuilds":0,"acceptance_delta":0,
        "new_mathematical_verification":False,"project_code_invoked":False,
        "prior_original_outcomes_modified":False,
        "receipt_acceptance_requires_successful_hydrate_return":True}
    receipt=json_bytes(result)
    receipt_stamp=exclusive_write(receipt_path,receipt)
    final_bindings,final_stamps,final_total=input_inventory(destination,expected,pins,88,RAW_MEMBER_BYTES)
    assert final_bindings==bindings and final_stamps==after and final_total==total
    for path,(wanted,size),before in zip(control_paths,control_specs,controls):
        assert read_control(path,wanted,size)==before
    assert read_regular(receipt_path,len(receipt))==(receipt,receipt_stamp)
    assert shutil.disk_usage(destination).free>=MIN_FREE_BYTES
    return result
