"""Exact original254 carrier custody and closure review; no native acceptance.
Historical parts absent from the checkout are checked at their exact Git tree
path/mode/blob. Only actual available bytes are decoded and rehashed. This
audit never executes a provider, target, object, or archived runner.
"""
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import git_evidence_reuse as git

PREFIX = "research/checkpoints/four-base-two-exclusion-core-hosted254/"
NAME = PREFIX + "CLOSED_ACCEPTED_OBJECT_MANIFEST.json"
SCHEMA = "p196-closed-accepted-object-carriers-v1"
TARGET = "OneEightLow111FourBaseTwoExclusion"
PINS = {'CLOSED_ACCEPTED_OBJECT_MANIFEST.json': {'bytes': 98508, 'sha256': '6b518cfb3316fd0e77f0fe21d4c18dc3528d516c13e81fb14f32e8353fc6531c', 'git_blob_sha1': '0c77d20bd4bc5e93c9ccbcfba33c8e2a18cf7e89'}, 'ACCEPTED_OBJECT_IDENTITIES_55.json': {'bytes': 59974, 'sha256': '1b211f0ebaa673069553834951f3fd35b97b8e7dec89f5c4ab503ea148c6fb00', 'git_blob_sha1': '7b1965249bb8de62425eaafde774e5dc923fcf0e'}, 'review/ROOT_CURRENT_CONTROL_REVIEW_INPUTS.json': {'bytes': 631710, 'sha256': '94f0e9ffb9435d1f7f7ee6b2a5536559b4e39c6dd482d70301418431519b7f42', 'git_blob_sha1': '78c244e31e1edc3f87626f6fca6ef5caa03275cc'}, 'CURRENT_CONTROL_REVIEW.json': {'bytes': 25905, 'sha256': '68eb70b3caa6a58cf2d267acb8930512405fbadd6a09fbdda93f2cfa1a6a5857', 'git_blob_sha1': 'af0b68807bbbade37c81b145660c529694055ddd'}, 'source/OneEightLow111FourBaseTwoExclusion.lean.txt': {'bytes': 5544, 'sha256': '557d1d2c5ce631551837932418c7d5692d09bdc8aaf0d815d5df77b46339a717', 'git_blob_sha1': '6527536b2dba22ee53c19679130279fbed44f256'}, 'source/OneEightLow111FourBaseTwoExclusionAudit.lean.txt': {'bytes': 41238, 'sha256': '80310f2514e12cda2061ca196b318c9ff862296720f251b36dd90ff5d7795e44', 'git_blob_sha1': '6747a8b78561b140612e32bad5917ebe68d72397'}}

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def current(root, path):
    p = root / git.safe_path(path)
    require(p.is_file() and p.resolve() == p and not p.is_symlink(), "Missing or unsafe retained data: " + path)
    return p.read_bytes()

def pinned(root, name):
    raw = current(root, PREFIX + name)
    require(identity(raw) == PINS[name], "Exact original254 input differs: " + name)
    return raw

def parsed(raw):
    return json.loads(raw, object_pairs_hook=git.unique_object)

def read_manifest(root):
    value = parsed(pinned(root, "CLOSED_ACCEPTED_OBJECT_MANIFEST.json"))
    require(value.get("schema") == SCHEMA, "Wrong original254 manifest schema")
    return value

def declarations(value):
    for row in value["objects"]:
        for p in row["parts"]:
            yield p
        # Every explicitly path-bound historical admission or transport is
        # separately verified at its own original commit, never executed.
        def walk(v):
            if isinstance(v, dict):
                if {"commit", "path", "git_blob_sha1", "bytes", "sha256"} <= set(v):
                    yield v
                for child in v.values():
                    yield from walk(child)
            elif isinstance(v, list):
                for child in v:
                    yield from walk(child)
        yield from walk(row.get("admission"))
        yield from walk(row.get("provenance"))

def has_local(root, path):
    p = root / git.safe_path(path)
    return p.is_file() and p.resolve() == p and not p.is_symlink()

def validate_identity(row):
    require(type(row.get("bytes")) is int and 0 < row["bytes"] <= 64*1024*1024
            and re.fullmatch(r"[0-9a-f]{64}", row.get("sha256", ""))
            and re.fullmatch(r"[0-9a-f]{40}", row.get("git_blob_sha1", "")),
            "Malformed exact carrier identity")

def check_part(root, row):
    validate_identity(row)
    path = git.safe_path(row["path"])
    require(path.startswith("research/checkpoints/") and re.fullmatch(r"[0-9a-f]{40}", row["commit"])
            and row.get("mode", "100644") == "100644", "Unsafe original carrier pin")
    if has_local(root, path):
        raw = current(root,path)
        require(identity(raw) == {k:row[k] for k in identity(raw)}, "Live carrier bytes differ: " + path)
        return raw, "live-exact-bytes"
    mode, oid = git.lookup(root,row["commit"],path)
    require((mode,oid) == ("100644",row["git_blob_sha1"]), "Retained carrier tree differs: " + path)
    # Do not trigger lazy or network payload fetching. If bytes really are
    # in the authorized local Git object store, check them as well.
    try:
        raw=git.git(root,"cat-file","blob",oid)
    except subprocess.CalledProcessError:
        return None,"historical-tree-metadata-only"
    require(identity(raw) == {k:row[k] for k in identity(raw)}, "Retained Git carrier bytes differ: " + path)
    return raw,"historical-exact-bytes"

def decode_object(row, raw):
    if row["encoding"] in ("base64", "base64-gzip"):
        raw=base64.b64decode(raw,validate=True)
    if row["encoding"] in ("gzip", "base64-gzip"):
        if row.get("compressed_object") is not None:
            require(identity(raw) == row["compressed_object"], "Compressed carrier differs")
        with gzip.GzipFile(fileobj=io.BytesIO(raw)) as stream:
            raw=stream.read(row["expected_object"]["bytes"]+1)
    require(identity(raw)=={k:row["expected_object"][k] for k in identity(raw)}, "Decoded original object differs")

def verify(root, value):
    root=Path(root).resolve()
    require(read_manifest(root)==value, "Original254 manifest differs")
    history=parsed(pinned(root,"ACCEPTED_OBJECT_IDENTITIES_55.json"))
    review=parsed(pinned(root,"review/ROOT_CURRENT_CONTROL_REVIEW_INPUTS.json"))
    control=parsed(pinned(root,"CURRENT_CONTROL_REVIEW.json"))
    source=pinned(root,"source/OneEightLow111FourBaseTwoExclusion.lean.txt")
    audit=pinned(root,"source/OneEightLow111FourBaseTwoExclusionAudit.lean.txt")
    require(review["closed"]==value and review["source"]["text"].encode()==source
            and review["audit"]["text"].encode()==audit
            and review["identity"]["text"].encode()==pinned(root,"ACCEPTED_OBJECT_IDENTITIES_55.json"),
            "Retained independent review input differs")
    require(control["exact_current"]["closure"] == {**PINS["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"],"mode":"100644"}
            and control["native_execution"] is False and control["provider_execution"] is False
            and control["counts"]=={"pass":157,"total":157}, "Original control review scope differs")
    require(value["complete"] is True and not value["unresolved"] and value["activation_enabled"] is False
            and value["target_order"]==[TARGET]
            and history["complete"] is True and not history["unresolved"]
            and history["status"]=="COMPLETE_HISTORICAL_IDENTITIES_NOT_FRESH_COLOCATED_CACHE"
            and value["physical_custody_sha256"]==PINS["ACCEPTED_OBJECT_IDENTITIES_55.json"]["sha256"],
            "Historical scope or physical identity count differs")
    baseline=review["closed50"]
    baseline_raw=(json.dumps(baseline,indent=2,ensure_ascii=False)+"\n").encode()
    require({**identity(baseline_raw),"mode":"100644"}==value["provenance"]["baseline_manifest"],
            "Retained prior50 manifest exact reconstruction differs")
    providers=history["objects"]; objects=value["objects"]; imports=value["accepted_imports"]
    old={x["module"]:x for x in baseline["objects"]}; identities={x["module"]:x for x in providers}
    selected={x["module"]:x for x in objects}
    require(len(providers)==len(identities)==55 and len(old)==50 and len(objects)==len(selected)==len(imports)==39
            and set(selected)==set(imports) and set(old)-set(selected)==set(value["provenance"]["excluded_11_LowerReturn_ancestors"]),
            "Historical provider count or exact subset differs")
    require(all(old[k]==row and baseline["accepted_imports"][k]==imports[k] for k,row in selected.items()),
            "Provider row or original import edge differs")
    source_imports=re.findall(rb"^import[ \t]+([A-Za-z0-9_.]+)[ \t]*$",source,re.M)
    require(source_imports==[b"OneEightLow111FourBaseTwoLowerOne"], "Target import scope differs")
    visited=set();active=set()
    def visit(k):
        if k=="Std":return
        require(k in selected and k not in active,"Missing import or dependency cycle: "+k)
        if k in visited:return
        active.add(k)
        for dep in imports[k]:visit(dep)
        active.remove(k);visited.add(k)
    visit(source_imports[0].decode())
    require(visited==set(selected),"Selected carriers do not exactly close target imports")
    from collections import Counter
    statuses=Counter();seen=set();decoded=0;declared_bytes=0;encoded_parts=0
    for row in objects:
        module=row["module"];expected=row["expected_object"];historical=identities[module]
        require(expected.get("module",module)==module and historical["binding_match"] is True and historical["symlink"] is False
                and all(expected[k]==historical[k] for k in ("bytes","sha256","git_blob_sha1","permissions"))
                and historical["expected"]=={k:expected[k] for k in ("bytes","sha256","git_blob_sha1")},
                "Historical accepted identity differs: "+module)
        validate_identity(expected)
        require(row["encoding"] in {"gzip","base64-gzip","base64"},"Unknown carrier encoding")
        parts=row["parts"]; require([x["order"] for x in parts]==list(range(1,len(parts)+1)),"Carrier order differs")
        payload=[]
        for part in parts:
            require(part["path"] not in seen,"Repeated carrier path");seen.add(part["path"])
            raw,status=check_part(root,part);statuses[status]+=1;encoded_parts+=1;payload.append(raw)
        declared_bytes+=expected["bytes"]
        if all(x is not None for x in payload):
            decode_object(row,b"".join(payload));decoded+=1
    require(encoded_parts==99 and declared_bytes==91934472,"Original encoded part or declared object totals differ")
    # Validate additional explicit receipt/transport Git references, if any.
    side=Counter()
    for row in declarations(value):
        if row["path"] not in seen:
            _,status=check_part(root,row);side[status]+=1;seen.add(row["path"])
    return {"selected_provider_count":39,"historical_identity_count":55,"encoded_parts":encoded_parts,
            "declared_decoded_bytes":declared_bytes,"decoded_objects_rehashed":decoded,
            "carrier_status_counts":dict(statuses),"receipt_status_counts":dict(side),
            "all_payload_bytes_rehashed":decoded==39,"compiler_acceptance_claimed":False,
            "proofs_rerun_by_this_review":False,
            "note":"Exact original reviewed 39-provider closure and historical custody metadata. Missing historical physical bytes are not claimed rehashed or runnable; no new admission."}

def inspect(name,value,rows,*,root):
    if name!=NAME:return None
    result={"path":name,"schema":SCHEMA,"status":"needs-schema-review","compiler_acceptance_claimed":False}
    try:
        result.update(verify(root,value));result["status"]="inspected-archive-metadata"
    except (ValueError,KeyError,TypeError,OSError,subprocess.SubprocessError) as error:
        result["error"]=str(error)
    return result
