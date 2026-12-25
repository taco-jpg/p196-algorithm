#!/usr/bin/env python3
"""Data-only restoration of the exact root-accepted 299 source/object pairs."""
from pathlib import Path, PurePosixPath
import base64, hashlib, json, os, re, stat, urllib.request, zlib

REPOSITORY="taco-jpg/p196-algorithm"
MANIFEST_SHA="13fe015544347d0551a2d44fcfcee874b1351982f721227cb9c55a1e44cbd772"
REGISTRY_SHA="675da3ec9111bdb5af73d5cc6c6c396f31959adc30e71e6c898afd74838fe537"
BUNDLE_SHA="59c46aeb5122f0a0d362af73d1be27a47e1ce9b5563dccc29287933d982cf9a9"
BUNDLE_BYTES=75136691
RAW_MEMBER_BYTES=170826380

def digest(body):
    return hashlib.sha256(body).hexdigest()

def safe(name):
    p=PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts and "\\" not in name
    assert p.as_posix()==name
    return p

def fetch_blob(pin):
    assert re.fullmatch(r"[0-9a-f]{40}",pin["blob"])
    assert 0<pin["bytes"]<=2*1024**2
    url="https://api.github.com/repos/"+REPOSITORY+"/git/blobs/"+pin["blob"]
    headers={"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
             "User-Agent":"p196-exact-accepted299-data-hydration"}
    token=os.environ.get("GH_TOKEN")
    if token:
        headers["Authorization"]="Bearer "+token
    request=urllib.request.Request(url,headers=headers)
    with urllib.request.urlopen(request,timeout=60) as response:
        assert response.status==200
        wire=response.read(2*pin["bytes"]+65536)
    value=json.loads(wire)
    assert value["sha"]==pin["blob"] and value["size"]==pin["bytes"]
    assert value["encoding"]=="base64"
    body=base64.b64decode("".join(value["content"].split()),validate=True)
    assert len(body)==pin["bytes"] and digest(body)==pin["sha256"]
    assert hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest()==pin["blob"]
    return body

def hydrate(manifest_path,registry_path,destination,receipt_path):
    """Fetch immutable data, validate all 598 members, and write fresh readonly files."""
    manifest_path=Path(manifest_path);registry_path=Path(registry_path)
    destination=Path(destination);receipt_path=Path(receipt_path)
    assert __debug__
    assert not destination.exists() and not destination.is_symlink()
    assert not receipt_path.exists()
    mb=manifest_path.read_bytes();assert digest(mb)==MANIFEST_SHA
    manifest=json.loads(mb)
    assert manifest["schema"]=="p196.accepted299.exact-hydration-bundle-manifest.v1"
    assert manifest["repository"]==REPOSITORY
    assert manifest["registry"]["count"]==299 and manifest["registry"]["sha256"]==REGISTRY_SHA
    bundle=manifest["bundle"]
    assert bundle["schema"]=="p196.accepted299.exact-readonly-hydration-bundle.v1"
    assert bundle["sha256"]==BUNDLE_SHA and bundle["bytes"]==BUNDLE_BYTES
    assert bundle["module_count"]==299 and bundle["member_count"]==598
    assert bundle["raw_member_bytes"]==RAW_MEMBER_BYTES
    parts=manifest["parts"]
    assert len(parts)==36 and [p["index"] for p in parts]==list(range(36))
    assert sum(p["bytes"] for p in parts)==BUNDLE_BYTES
    raw=bytearray()
    fetched=[]
    for pin in parts:
        body=fetch_blob(pin)
        raw.extend(body)
        fetched.append({k:pin[k] for k in ("index","blob","sha256","bytes")})
    assert len(raw)==BUNDLE_BYTES and digest(raw)==BUNDLE_SHA
    packet=json.loads(raw)
    assert packet["schema"]==bundle["schema"]
    assert packet["module_count"]==299 and packet["member_count"]==598
    assert packet["raw_member_bytes"]==RAW_MEMBER_BYTES
    assert packet["proof_executions"]==packet["accepted_proof_rebuilds"]==0
    rb=registry_path.read_bytes()
    assert digest(rb)==REGISTRY_SHA and rb==packet["registry"]["utf8"].encode()
    assert packet["registry"]["sha256"]==REGISTRY_SHA and packet["registry"]["bytes"]==len(rb)
    registry=json.loads(rb)
    assert registry["count"]==299 and len(registry["pairs"])==299
    expected={}
    names=set()
    for binding in registry["pairs"]:
        name=binding["module"]
        assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",name) and name not in names
        names.add(name)
        for kind,prefix,extension in (("source","sources/",".lean"),("object","lib/",".olean")):
            rel=prefix+name.replace(".","/")+extension
            assert rel not in expected
            expected[rel]=(name,kind,binding[kind+"_sha256"])
    files=packet["files"]
    assert len(files)==598 and set(files)==set(expected)
    destination.mkdir(parents=True)
    restored=[]
    total=0
    for rel in sorted(expected):
        binding=files[rel];name,kind,wanted=expected[rel]
        assert binding["module"]==name and binding["kind"]==kind
        assert binding["sha256"]==wanted and binding["mode"]==0o444
        assert binding["encoding"]=="zlib-base64" and 0<binding["bytes"]<=RAW_MEMBER_BYTES
        encoded=base64.b64decode(binding["data"],validate=True)
        stream=zlib.decompressobj()
        body=stream.decompress(encoded,binding["bytes"]+1)
        assert stream.eof and not stream.unconsumed_tail and not stream.unused_data
        assert len(body)==binding["bytes"] and digest(body)==wanted
        path=destination/safe(rel)
        path.parent.mkdir(parents=True,exist_ok=True)
        assert not path.exists() and not path.is_symlink()
        with path.open("xb") as f:
            f.write(body)
        path.chmod(0o444)
        st=path.stat()
        assert stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode)==0o444 and st.st_nlink==1
        assert digest(path.read_bytes())==wanted
        total+=len(body)
        restored.append({"path":rel,"module":name,"kind":kind,"sha256":wanted,
                         "bytes":len(body),"mode":0o444})
    assert total==RAW_MEMBER_BYTES
    observed={p.relative_to(destination).as_posix() for p in destination.rglob("*") if p.is_file()}
    assert observed==set(expected)
    result={"schema":"p196.accepted299.hosted-data-hydration-result.v1",
            "status":"EXACT_ACCEPTED_INPUT_BYTES_RESTORED",
            "manifest_sha256":MANIFEST_SHA,"bundle_sha256":BUNDLE_SHA,
            "registry_sha256":REGISTRY_SHA,"accepted_pairs":299,"members":restored,
            "raw_member_bytes":total,"fetched_parts":fetched,
            "materialization":"fresh_readonly_files_from_exact_immutable_bytes",
            "hardlinks_or_original_inodes_claimed":False,
            "proof_invocations":0,"accepted_proof_rebuilds":0,
            "original_native03_outputs_recreated":False,
            "original_acceptance_and_interruption_statuses_changed":False}
    with receipt_path.open("x") as f:
        json.dump(result,f,indent=2);f.write("\n")
    return result
