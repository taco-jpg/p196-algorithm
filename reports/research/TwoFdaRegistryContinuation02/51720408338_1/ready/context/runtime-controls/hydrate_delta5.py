#!/usr/bin/env python3
"""Data-only addition of five immutable accepted pairs to the exact299 base."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, sys, urllib.request, zlib
sys.dont_write_bytecode=True

REPOSITORY="taco-jpg/p196-algorithm"
CHECKPOINT="c73cecbbb4bcfc0aac3996bee206322ae29d501f"
MANIFEST_SHA="0a8206c0da06f430c1d0a9f213ce526779b58af25e81577ae5fcdb3f099e663c"
OLD_REGISTRY_SHA="675da3ec9111bdb5af73d5cc6c6c396f31959adc30e71e6c898afd74838fe537"
NEW_REGISTRY_SHA="8df43c173bf5849d22067516ed7f080402468a2e62fe40374061880b039c222f"
BUNDLE_SHA="2a617107bbe3cec571d67f75d921a7447ebe96e432bb146b54b0acfebc880140"
BUNDLE_BYTES=1852641
BASE_RAW_BYTES=170826380
ADDED_RAW_BYTES=3429465
TOTAL_RAW_BYTES=174255845
ROOT_RECEIPTS={
 "closing":("e701342bd76c4c8b859a42d2be6461b7a09e2edf","3dc460b39ebf3bdddfae51e90a58e0579ebd08224dda446b65f57fe2f55a2a65",173866,2),
 "remainder":("ca484b4ade8597ac62a244bc26e88cfe80b9f78e","1269f8d211b07cc0ba40d2750c46cd8e2b5291096b6e51bed196b972c3875903",178762,3)}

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
             "User-Agent":"p196-exact-accepted299-to304-data-hydration"}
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
    assert 0<record["bytes"]<=ADDED_RAW_BYTES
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

def hydrate(manifest_path,old_registry_path,new_registry_path,destination,receipt_path):
    """Verify the exact299 base, add ten fresh files, then verify all608."""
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
    assert manifest["schema"]=="p196.accepted299-to304.exact-hydration-delta-manifest.v1"
    assert manifest["repository"]==REPOSITORY and manifest["checkpoint"]["commit"]==CHECKPOINT
    assert manifest["old_registry"]["count"]==299 and manifest["old_registry"]["sha256"]==OLD_REGISTRY_SHA
    assert manifest["new_registry"]["count"]==304 and manifest["new_registry"]["sha256"]==NEW_REGISTRY_SHA
    base=manifest["base_bundle"]
    assert base["unchanged"] is True and base["raw_member_bytes"]==BASE_RAW_BYTES
    assert base["manifest_sha256"]=="13fe015544347d0551a2d44fcfcee874b1351982f721227cb9c55a1e44cbd772"
    assert base["bundle_sha256"]=="59c46aeb5122f0a0d362af73d1be27a47e1ce9b5563dccc29287933d982cf9a9"
    assert base["original_hydrator_sha256"]=="35d4686ac52983eee24115533f23ce8018ca31bd969fb51ae509003f7ab931cb"
    oldb=read_control(old_registry_path,OLD_REGISTRY_SHA)
    newb=read_control(new_registry_path,NEW_REGISTRY_SHA)
    old,old_expected=registry_members(json.loads(oldb),299)
    new,new_expected=registry_members(json.loads(newb),304)
    assert all(new.get(name)==record for name,record in old.items())
    added=set(new)-set(old)
    assert len(added)==5
    delta_expected={rel:record for rel,record in new_expected.items() if record[0] in added}
    assert len(delta_expected)==10 and set(old_expected).isdisjoint(delta_expected)
    _,old_identities,old_total=inventory(destination,old_expected)
    assert old_total==BASE_RAW_BYTES
    for rel in delta_expected:
        path=destination/safe(rel)
        assert not path.exists() and not path.is_symlink()
    bundle=manifest["bundle"]
    assert bundle["schema"]=="p196.accepted299-to304.exact-readonly-delta-bundle.v1"
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    assert bundle["added_pairs"]==5 and bundle["member_count"]==10
    assert bundle["raw_member_bytes"]==ADDED_RAW_BYTES and bundle["total_raw_member_bytes"]==TOTAL_RAW_BYTES
    parts=manifest["parts"]
    assert len(parts)==1 and [p["index"] for p in parts]==[0]
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray();fetched=[]
    for pin in parts:
        raw.extend(fetch_blob(pin))
        fetched.append({key:pin[key] for key in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    packet=json.loads(raw)
    assert packet["schema"]==bundle["schema"] and packet["checkpoint"]==manifest["checkpoint"]
    assert packet["added_pair_count"]==5 and packet["member_count"]==10
    assert packet["raw_member_bytes"]==ADDED_RAW_BYTES
    assert packet["base_raw_member_bytes"]==BASE_RAW_BYTES and packet["total_raw_member_bytes"]==TOTAL_RAW_BYTES
    assert packet["proof_invocations"]==packet["accepted_proof_rebuilds"]==0
    assert packet["later_corridor_or_splice_pairs_included"] is False
    for label,body,wanted,count in (("old_registry",oldb,OLD_REGISTRY_SHA,299),("new_registry",newb,NEW_REGISTRY_SHA,304)):
        item=packet[label]
        assert item["utf8"].encode()==body and item["sha256"]==wanted
        assert item["bytes"]==len(body) and item["count"]==count
    assert packet["pairs"]==manifest["pairs"]==[new[name] for name in sorted(added)]

    assert set(packet["root_acceptance_receipts"])==set(ROOT_RECEIPTS)
    assert set(manifest["root_acceptance_receipts"])==set(ROOT_RECEIPTS)
    accepted=set()
    for group,(blob,sha,size,count) in ROOT_RECEIPTS.items():
        encoded=packet["root_acceptance_receipts"][group]
        pin=manifest["root_acceptance_receipts"][group]
        assert (encoded["blob"],encoded["sha256"],encoded["bytes"])==(blob,sha,size)
        assert (pin["blob"],pin["sha256"],pin["bytes"])==(blob,sha,size)
        assert encoded["checkpoint_path"]==pin["checkpoint_path"]
        rb=bounded_decode(encoded)
        assert git_blob(rb)==blob
        receipt=json.loads(rb)
        assert receipt["schema"]=="p196.root-original-hosted-group-acceptance.v1"
        assert receipt["status"]=="ACCEPT_COMPLETE_ORIGINAL_TRIPLES_ONLY"
        assert receipt["group"]==group and receipt["input_count"]==299
        assert receipt["input_registry_sha256"]==OLD_REGISTRY_SHA
        assert receipt["new_accepted_count"]==len(receipt["accepted_pairs"])==count
        assert receipt["all598_input_bytes_verified"] is True
        assert receipt["proof_tool_invocations_by_this_audit"]==0
        assert receipt["source_commit"]=="52268e27ab7a70d970efbad8a7ef7d4b67b93fca"
        assert receipt["run_id"]=="51715795281" and receipt["run_attempt"]==1
        assert receipt["original_master_status_unchanged"]==("failed" if group=="closing" else "passed")
        for pair in receipt["accepted_pairs"]:
            name=pair["module"]
            assert name in added and name not in accepted
            accepted.add(name)
            assert pair["source_sha256"]==new[name]["source_sha256"]
            assert pair["object_sha256"]==new[name]["object_sha256"]
            assert [s["stage"] for s in pair["stages"]]==["build","replay","endpoint_audit"]
            assert all(s["exit_code"]==0 for s in pair["stages"])
    assert accepted==added
    files=packet["files"]
    assert len(files)==10 and set(files)==set(delta_expected)==set(manifest["member_bindings"])
    decoded={};added_total=0
    for rel,(name,kind,wanted) in sorted(delta_expected.items()):
        record=files[rel]
        assert record["module"]==name and record["kind"]==kind
        assert record["sha256"]==wanted and record["mode"]==0o444
        assert {key:record[key] for key in ("module","kind","sha256","bytes","mode")}==manifest["member_bindings"][rel]
        body=bounded_decode(record)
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
    assert len(members)==608 and total==TOTAL_RAW_BYTES
    assert all(final_identities[rel]==identity for rel,identity in old_identities.items())
    result={"schema":"p196.accepted299-to304.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED304_INPUT_BYTES_RESTORED",
            "checkpoint_commit":CHECKPOINT,"manifest_sha256":MANIFEST_SHA,
            "bundle_sha256":BUNDLE_SHA,"old_registry_sha256":OLD_REGISTRY_SHA,
            "new_registry_sha256":NEW_REGISTRY_SHA,"accepted_pairs":304,
            "added_pairs":5,"members":608,"member_bindings":members,
            "raw_member_bytes":total,"added_raw_member_bytes":added_total,
            "base_raw_member_bytes":old_total,"fetched_parts":fetched,
            "old299_bytes_modes_inodes_unchanged":True,
            "materialization":"ten_fresh_readonly_files_added_to_exact_299",
            "original_artifact_inodes_or_hardlinks_claimed":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_acceptance_and_interruption_statuses_changed":False,
            "later_corridor_or_splice_pairs_included":False}
    with receipt_path.open("x") as output:
        json.dump(result,output,indent=2);output.write("\n")
    return result
