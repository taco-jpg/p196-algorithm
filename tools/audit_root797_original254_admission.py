"""Verify the exact original254 admitted native evidence packet, without replay.
The only virtual members are a flat public receipt and an encoded object;
both are checked from actual retained bytes. Historical admission is not a
fresh native run or proof of the full conjecture.
"""
import base64
import hashlib
import json
from pathlib import Path
import stat
import git_evidence_reuse as git

PREFIX="research/checkpoints/four-base-two-exclusion-native254-admitted/"
NAME=PREFIX+"PUBLIC_EVIDENCE_MANIFEST.json"
SCHEMA="p196-public-admitted-evidence-v1"
MODULE="OneEightLow111FourBaseTwoExclusion"
PINS={'PUBLIC_EVIDENCE_MANIFEST.json': {'bytes': 3576, 'sha256': 'd33a0ef112e2f7063f3b19945fd177b741c296444ddde49d0f636b9e83176c33', 'git_blob_sha1': '8702378bd01c3c753af14f42f013910ca8ae9d7e'}, 'MEMBER_INDEX.json': {'bytes': 7111, 'sha256': '2c0dcc55b49104935aa51de376aa921230fa936c72f0ec7a4bf811d02e820f93', 'git_blob_sha1': 'b90ce5da58d6d9df7f45d9f2d33ba286ca1ed4c7'}}

def require(test,message):
    if not test:raise ValueError(message)

def digest(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def parse(raw):return json.loads(raw,object_pairs_hook=git.unique_object)

def current(root,path):
    p=root/git.safe_path(path)
    require(p.is_file() and not p.is_symlink() and p.resolve()==p
            and not (p.stat().st_mode & stat.S_IXUSR),"Missing, unsafe or changed file mode: "+path)
    return p.read_bytes()

def match(raw,pin):
    return digest(raw)=={k:pin[k] for k in ("bytes","sha256","git_blob_sha1")}

def verify(root,value):
    root=Path(root).resolve()
    for name,pin in PINS.items():
        require(match(current(root,PREFIX+name),pin),"Immutable native evidence input changed: "+name)
    require(parse(current(root,NAME))==value and value["schema"]==SCHEMA,"Manifest identity differs")
    index=parse(current(root,PREFIX+"MEMBER_INDEX.json"))
    require(index["schema"]=="p196-original254-admission-members-v1" and len(index["files"])==21,
            "Exact member inventory differs")
    files={row["path"]:row for row in index["files"]}
    require(len(files)==21 and all(k.startswith(PREFIX) for k in files),"Duplicate or external member")
    retained={}
    for path,row in files.items():
        raw=current(root,path);require(row["mode"]=="100644" and match(raw,row),"Indexed exact member differs: "+path)
        retained[path]=raw
    def read(name):return parse(retained[PREFIX+name])
    bind=read("PUBLIC_EVIDENCE_BINDINGS.json");admit=read("ROOT_COMPONENT_ADMISSION.json");intake=read("ROOT_NATIVE_INTAKE.json")
    workflow=read("ORIGINAL_WORKFLOW_AND_ARTIFACT.json");receipt=read("LEAN_VERIFICATION.redacted.json")
    require(bind["status"]=="PASS" and bind["native_reruns"]==0 and
            bind["files"]==[{**v,"verified":True} for v in value["files"]],"Original public binding rows differ")
    wire=hashlib.sha256(json.dumps(value,sort_keys=True,separators=(",",":"),ensure_ascii=False).encode()).hexdigest()
    require(wire==bind["wire_manifest"]["manifest_sha256"]==bind["wire_manifest"]["bundle_id"]
            and bind["wire_manifest"]["event"]=="END" and bind["wire_manifest"]["chunks"]==value["total_chunks"]==21,
            "Original canonical wire-manifest identity differs")
    require(value["file_count"]==len(value["files"])==5 and value["target_order"]==value["admitted_modules"]==[MODULE]
            and value["provider_file_exports"]==0 and sum(x["bytes"] for x in value["files"])==value["total_raw_bytes"]==572663,
            "Original single-target export scope differs")
    require([x["file_index"] for x in value["files"]]==list(range(5))
            and sum(x["chunk_count"] for x in value["files"])==21,"Wire order or chunk totals differ")
    obj=admit["object"];parts=obj["parts"]
    require(obj["encoding"]=="base64" and [p["order"] for p in parts]==[1,2,3,4],"Encoded object part order differs")
    encoded=[]
    for p in parts:
        require(p["path"] in files and all(p[k]==files[p["path"]][k] for k in ("bytes","sha256","git_blob_sha1","mode")),"Exact object part binding differs")
        data=retained[p["path"]];require(data.endswith(b"\n") and b"\n" not in data[:-1],"Encoded part line framing differs")
        encoded.append(data[:-1])
    decoded=base64.b64decode(b"".join(encoded),validate=True)
    require(match(decoded,obj) and match(decoded,intake["object"]),"Decoded native object differs")
    logical={"public/LEAN_VERIFICATION.redacted.json":"LEAN_VERIFICATION.redacted.json"}
    for file in value["files"]:
        path=file["path"]
        if file["role"]=="admitted_leaf_object":
            require(path=="objects/"+MODULE+".olean" and all(file[k]==obj[k] for k in file),"Leaf object manifest binding differs");raw=decoded
        else:
            relative=logical.get(path,path);raw=retained[PREFIX+relative]
        require(match(raw,file),"Virtual or retained public member identity differs: "+path)
    require(match(retained[PREFIX+"LEAN_VERIFICATION.redacted.json"],admit["full_receipt"])
            and match(retained[PREFIX+"ROOT_NATIVE_INTAKE.json"],admit["root_native_intake"])
            and match(retained[PREFIX+"source/"+MODULE+".lean.txt"],admit["source"])
            and match(retained[PREFIX+"source/"+MODULE+"LiteralAudit.lean.txt"],admit["full_literal_audit"]),"Admission source or receipt pins differ")
    native=admit["actual_native"];github=receipt["github"];run=workflow["run"];item=receipt["modules"][0]
    require(run["id"]==native["run_id"]==int(github["GITHUB_RUN_ID"])==52676464163
            and run["head_sha"]==native["commit"]==github["GITHUB_SHA"]
            and run["status"]=="completed" and run["conclusion"]=="success","Original run identity differs")
    require(admit["status"]=="ADMITTED_ACTUAL_STRICT_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"
            and receipt["accepted_modules"]==receipt["target_order"]==[MODULE]
            and len(receipt["modules"])==1 and item["module"]==MODULE and item["accepted"] is True
            and item["compiled_object"]["bytes"]==len(decoded) and item["compiled_object"]["sha256"]==digest(decoded)["sha256"]
            and item["source_query_outputs"]==item["audit_query_outputs"]==4
            and item["full_literal_declarations"]==2,"Original target stage/identity result differs")
    stages=receipt["stages"][item["stage_offset"]:]
    require([s["kind"] for s in stages]==["compile","default_replay","full_literal_audit"]
            and len(admit["actual_stages"])==3,"Exact original three leaf stages differ")
    for stage,declared in zip(stages,admit["actual_stages"]):
        require(stage["kind"]==declared["kind"] and stage["returncode"]==declared["returncode"]==0
                and stage["protected_unchanged"] is True and declared["protected_unchanged"] is True
                and stage["log"]==declared["log"] and digest(retained[PREFIX+stage["log"]["path"]])["sha256"]==stage["log"]["sha256"],
                "Original leaf stage or exact log correspondence differs")
    require(intake["status"]=="PASS_ROOT_INDEPENDENT_ACTUAL_RECEIPT_AND_OUTPUT_BINDINGS"
            and intake["counts"]=={"checks":39,"failed":0,"source_queries":4,"audit_queries":4,"leaf_stages":3,"accepted_providers":39}
            and intake["full_conjecture"]==admit["mathematical_result"]["p196"]=="UNRESOLVED"
            and admit["mathematical_result"]["global_result_claimed"] is False
            and admit["providers"]["count"]==39 and admit["providers"]["compile_count"]==admit["providers"]["replay_count"]==0,
            "Original bounded admission scope differs")
    return {"exact_members":21,"public_exported_members":5,"decoded_object_bytes":len(decoded),
            "original_native_run_id":native["run_id"],"original_recorded_leaf_stages":3,
            "proofs_rerun_by_this_review":False,"compiler_acceptance_claimed":False,
            "recorded_original_admission":admit["status"],"full_conjecture":"UNRESOLVED",
            "note":"All actual public member and decoded leaf bytes rehashed. Original historical strict compile/replay/audit receipts checked, not rerun."}

def inspect(name,value,rows,*,root):
    if name!=NAME:return None
    result={"path":name,"schema":SCHEMA,"status":"needs-schema-review","compiler_acceptance_claimed":False}
    try:
        result.update(verify(root,value));result["status"]="inspected-archive-metadata"
    except (ValueError,KeyError,TypeError,OSError) as error:result["error"]=str(error)
    return result
