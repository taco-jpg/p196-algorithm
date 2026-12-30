"""Frozen researcher532 current-mask checkpoint custody, not a new Lean replay."""
import base64
import hashlib
import io
import json
from pathlib import PurePosixPath
import re
import tarfile

PREFIX = "research/checkpoints/current-mask-quotient-196/"
PINS = {
    "EVIDENCE_SNAPSHOT_MANIFEST.json": ("97594bd51fe7888e44fbc511e699700cd0ef87e9", "92d488563fe917be14f4bdb60449d48dab51da1e55cc98db13fad0aa6a1d5835", 32745, 195),
    "RECOVERY_MANIFEST.json": ("abb83b8a9db20c7c8d733d16185c7e99f1f00f5c", "5bdcb41f03353df9f1173141bd896fb59eb8754b07099e3c5683f51a2a65baa8", 3730, 15),
    "evidence/quotient-instance-evidence/dependency-source-object-manifest.json": ("204863bfc5a038fa11f3e619f63aae2e37318bb7", "3dc693db5e158c7cc458919d8ac35acca64a4e1ab23626539b3441eff521403a", 16194, 33),
    "evidence/quotient-instance-evidence/native-source-data-manifest.json": ("9e0aaadb188ceaaebea7c122a1cf2cbdbc019c60", "3493f681ce47f95ce9c94664ed1a2367e20e845e09f6dbc0beb4cead240d2d2a", 1600, 10),
    "evidence/quotient-proof-evidence/dependency-source-object-manifest.json": ("4dff4988260e368819df8d0b8493bf8db3bff107", "d8e846081792670625c1bfbbb87564c75c95134acae530bb1a03fc8b3e61f697", 15322, 31),
    "native/RECOVERY_MANIFEST.json": ("636a4e2653f3031d0abd2f0a10afa407134d7182", "53a1d59d473560868de11b39caa39cb88d509529b4c37856c3f55ce8910ef4d7", 186186, 10),
    "native/differential_logs/manifest.json": ("4679d5cf6b5369302e28655dc0174d60a443f469", "fe0d2ae36cec859caee14adac2a83e47f85a686054e1b597b4fa579e516b0e60", 12469, 87),
    "proof/dependency-source-object-manifest.json": ("4dff4988260e368819df8d0b8493bf8db3bff107", "d8e846081792670625c1bfbbb87564c75c95134acae530bb1a03fc8b3e61f697", 15322, 31),
}
SUPPORT_PINS = {
    "native/RECOVERY_RECEIPT.json": ("3c101fabbb3288ddee4263df9f8ce5ca5f0869b8", "99055040f3a9e8ae832c878ff488d5252d88e9dd8bb817d949393f993cf2b021",409),
    "native/RECOVERY_VERIFICATION.json": ("83f1e4376cbb2fa4613c88e182621e65c4a4e275", "cf00a7765e6e6629841a42d73827c1d3564b3791e55156adeb8d60b3b024efcc",763),
    "native/NATIVE_RECEIPT.json": ("6f1c984a2a672ea52a2c2b6915537ae8aa48303c", "25571e905c8107cd0fb0b231dfe09a7170fe539b6628de47f6620ef39beb367a",10562),
    "native/EXTRACTION.json": ("f68a4c007bcbf730c541d439898d32313ccb7397", "a563352516324783d980ecbdf307246466f77ab4b3dff680d3675d31dd89a0aa",1587),
    "native/RECOVERY_SMALL.tar.gz": ("d86a80d9465aa05d9750cda0bd8ed80c41b3ba80", "b3c0a25f45b5a52277614bd5562fafe1f00c69eae7e594a1be9a1d4252718365",2742161),
}
# Explicit original local workspace inventory entries absent from the retained
# checkout and the actual recovery archives. Their hashes are historical records,
# not verified or claimed present. They cannot authorize another missing row.
LOCAL_DIFFERENTIAL = frozenset({
    "base/filter6.dfa", "compare_quotient", "compare_quotient_plain",
    "compare_quotient_pruned", "learner/check_samples",
    "original/compact.hpp", "original/compare.cpp", "original/emit_reset.cpp",
    "original/run.sh", "original/search_resets.py", "run_differential.py",
    "validate_quotient",
})
SUPPORT_MODULES = frozenset("P196.FoldedDFAMonitor."+s for s in
                            ("CurrentMaskQuotient", "CurrentMaskInstance", "CurrentMaskInstanceData"))


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def ident(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(), sha(raw), len(raw)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def rel(path):
    return (isinstance(path, str) and bool(path) and
            PurePosixPath(path).as_posix() == path and
            not PurePosixPath(path).is_absolute() and
            ".." not in PurePosixPath(path).parts and path != ".")


def digest(x):
    return isinstance(x, str) and re.fullmatch(r"[0-9a-f]{64}", x) is not None


def rawfile(root, target):
    require(rel(target), "unsafe retained path: "+str(target))
    p = root/target
    require(p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(root.resolve()),
            "missing or unsafe retained payload: "+target)
    return p.read_bytes()


def pinned(root, target, pin):
    raw = rawfile(root, PREFIX+target)
    require(ident(raw) == pin[:3], "frozen historical payload differs: "+target)
    return raw


def verified(raw, expected, size, label):
    require(digest(expected) and type(size) is int and size >= 0, "bad bound row: "+label)
    require((sha(raw),len(raw)) == (expected,size), "historical payload mismatch: "+label)


def archive_rows(raw, count):
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:*") as tar:
        members = tar.getmembers()
        require(len(members)==count and all(m.isfile() and rel(m.name) for m in members)
                and len({m.name for m in members})==count, "archive member layout differs")
        return {m.name:tar.extractfile(m).read() for m in members}


def archive_result(rows,name,target,carrier,raw,expected,size):
    verified(raw,expected,size,target)
    rows.append({"manifest":name,"declared_path":target,"resolved_path":PREFIX+carrier,
                 "role":"historical-archive-member","expected_sha256":expected,
                 "actual_sha256":sha(raw),"bytes":len(raw),"expected_bytes":size,
                 "actual_git_blob_sha1":ident(raw)[0],"status":"verified-historical-archive",
                 "detail":"Exact bytes decoded from retained archive; no current proof replay."})


def recorded(rows,name,target,expected,size,role,detail,receipt):
    require(digest(expected) and type(size) is int and size >= 0,"bad historical identity: "+target)
    rows.append({"manifest":name,"declared_path":target,"resolved_path":PREFIX+receipt,
                 "role":role,"expected_sha256":expected,"expected_bytes":size,
                 "status":"recorded-historical-unavailable-bytes","detail":detail})


def live_result(root,rows,check,name,target,expected,size,historical=None):
    path = root / target
    if target.startswith("lean/") and not path.exists() and not path.is_symlink():
        from audit_relocated_lean_sources import RelocatedLeanAudit

        source = RelocatedLeanAudit(root).inspect(
            name, target, expected, size, None, "transported-file", None, historical
        )
        require(source is not None and source["status"] == "verified-historical-git",
                "Exact retained dependency source could not be verified: " + target
                + (": " + source.get("detail", "") if source else ""))
        source["role"] = "retained-current-mask-historical-payload"
        rows.append(source)
        return
    raw=rawfile(root,target)
    verified(raw,expected,size,target)
    check(name,target,expected,size,role="transported-file",historical=historical)
    rows[-1]["role"]="retained-current-mask-historical-payload"


def accepted_archive(root):
    v=json.loads(pinned(root,"RECOVERY_MANIFEST.json",PINS["RECOVERY_MANIFEST.json"]))
    require(v["p196_status"]=="unresolved" and v["source_tree_mutated"] is False and
            v["compiler_reruns"]==0 and v["accepted_support_module_count"]==3 and
            v["increment_module_count"]==46 and v["unique_candidate_graph_refutations"]==35 and
            len(v["parts"])==19 and v["archive_member_count"]==598,
            "accepted recovery scope differs")
    parts=[]
    for i,x in enumerate(v["parts"]):
        require(x["path"]==f"recovery/recovery{i:03d}.b64","recovery order differs")
        raw=rawfile(root,PREFIX+x["path"])
        verified(raw,x["sha256"],x["bytes"],x["path"]);parts.append(raw)
    raw=base64.b64decode(b"".join(parts),validate=True)
    verified(raw,v["archive_sha256"],v["archive_bytes"],v["archive_file"])
    a=archive_rows(raw,598)
    require(sum(map(len,a.values()))==v["archive_uncompressed_payload_bytes"]==23613092,
            "accepted archive byte coverage differs")
    require(sha(a["ARCHIVE_CONTENTS.json"])==v["archive_contents_sha256"],
            "accepted recovery archive contents digest differs")
    c=json.loads(a["ARCHIVE_CONTENTS.json"])
    require(c["p196_status"]=="unresolved" and c["accepted_support_modules"]==3 and
            c["increment_modules"]==46 and c["unique_graph_refutations"]==35 and
            len(c["accepted_modules"])==49 and c["registered_increment_endpoints"]==198 and
            set(c["files"])==set(a)-{"ARCHIVE_CONTENTS.json"} and
            sha(a["evidence/refutation-proof-evidence/HANDOFF.json"])==v["handoff_sha256"],
            "accepted archive history differs")
    for target,x in c["files"].items():
        verified(a[target],x["sha256"],x["bytes"],target)
    for mod,x in c["accepted_modules"].items():
        require(sha(a[x["source_path"]])==x["source_sha256"] and
                sha(a[x["object_path"]])==x["object_sha256"],"accepted archived module identity differs: "+mod)
    require({m for m,x in c["accepted_modules"].items() if x["category"]=="earlier_accepted_support"}==SUPPORT_MODULES,
            "support module scope differs")
    return v,a,c


def native_archive(root):
    v=json.loads(pinned(root,"native/RECOVERY_MANIFEST.json",PINS["native/RECOVERY_MANIFEST.json"]))
    receipt=json.loads(pinned(root,"native/RECOVERY_RECEIPT.json",SUPPORT_PINS["native/RECOVERY_RECEIPT.json"]))
    replay=json.loads(pinned(root,"native/RECOVERY_VERIFICATION.json",SUPPORT_PINS["native/RECOVERY_VERIFICATION.json"]))
    raw=pinned(root,"native/RECOVERY_SMALL.tar.gz",SUPPORT_PINS["native/RECOVERY_SMALL.tar.gz"])
    a=archive_rows(raw,645)
    require(v["status"]=="COMPUTATIONAL_CANDIDATES_ONLY_NO_POSITIVE_CERTIFICATE" and
            receipt["sha256"]==sha(raw) and receipt["bytes"]==len(raw) and
            receipt["manifest_sha256"]==PINS["native/RECOVERY_MANIFEST.json"][1] and
            a["RECOVERY_MANIFEST.json"]==pinned(root,"native/RECOVERY_MANIFEST.json",PINS["native/RECOVERY_MANIFEST.json"]) and
            len(v["directly_archived_files"])==receipt["direct_files"]==644 and
            len(v["derived_products"])==receipt["derived_products"]==51 and replay["exit_code"]==0,
            "native recovery custody or historical scope differs")
    require({x["path"] for x in v["directly_archived_files"]}==set(a)-{"RECOVERY_MANIFEST.json"},
            "native archive member coverage differs")
    for x in v["directly_archived_files"]:
        verified(a[x["path"]],x["sha256"],x["bytes"],x["path"])
    for x in v["derived_products"]:
        for p,h in (("learner","learner_sha256"),("guard","guard_sha256"),("saturated_mask_file","saturated_mask_file_sha256")):
            require(sha(a[x[p]])==x[h],"derived product input identity differs: "+x[p])
        require(x["events"] in a and all(digest(x[k]) for k in ("initial_sha256","saturated_sha256","transition_rows_sha256")),
                "derived product receipt malformed")
    for p,h in v["rebuild_source_hashes"].items():
        require(sha(a[p])==h,"rebuild source identity differs: "+p)
    local=v["local_matrix_archives"]
    require(len(local)==18 and sum(x["compressed_bytes"] for x in local)==v["compressed_local_matrix_bytes"]==receipt["compressed_local_matrix_bytes"]==118800612 and
            sum(x["original_bytes"] for x in local)==v["original_local_matrix_bytes"]==549872038,
            "local matrix historical coverage differs")
    require(all(x["byte_for_byte_verified"] is True and x["original_sha256"]==x["restored_sha256"] and
                digest(x["compressed_sha256"]) and digest(x["original_sha256"]) for x in local),
            "historical matrix receipt differs")
    return v,a


def inspect(name,value,rows,*,check,root):
    if not name.startswith(PREFIX) or name[len(PREFIX):] not in PINS:
        return None
    sub=name[len(PREFIX):]
    schema="exact frozen researcher532 current-mask historical custody"
    start=len(rows)
    try:
        require(json.loads(pinned(root,sub,PINS[sub]))==value and len(value)==PINS[sub][3],
                "parsed frozen manifest differs")
        if sub=="EVIDENCE_SNAPSHOT_MANIFEST.json":
            for p,x in value.items():
                require(rel(p),"unsafe snapshot path")
                live_result(root,rows,check,name,PREFIX+p,x["sha256"],x["bytes"])
        elif sub=="RECOVERY_MANIFEST.json":
            v,a,c=accepted_archive(root)
            for x in v["parts"]:
                live_result(root,rows,check,name,PREFIX+x["path"],x["sha256"],x["bytes"])
            for p,x in c["files"].items():
                archive_result(rows,name,p,"RECOVERY_MANIFEST.json",a[p],x["sha256"],x["bytes"])
        elif sub=="native/RECOVERY_MANIFEST.json":
            v,a=native_archive(root)
            for x in v["directly_archived_files"]:
                archive_result(rows,name,x["path"],"native/RECOVERY_SMALL.tar.gz",a[x["path"]],x["sha256"],x["bytes"])
            for x in v["local_matrix_archives"]:
                recorded(rows,name,x["compressed"],x["compressed_sha256"],x["compressed_bytes"],
                         "historical-local-matrix-transport",
                         "Original local gzip/reconstruction receipt retained; compressed matrix bytes not retained here or newly reconstructed.",
                         sub)
        elif sub=="native/differential_logs/manifest.json":
            _,a=native_archive(root)
            receipt=json.loads(pinned(root,"native/NATIVE_RECEIPT.json",SUPPORT_PINS["native/NATIVE_RECEIPT.json"]))
            extraction=json.loads(pinned(root,"native/EXTRACTION.json",SUPPORT_PINS["native/EXTRACTION.json"]))
            require(receipt["status"]=="synthetic_native_tests_passed" and receipt["research_candidate_replayed"] is False,
                    "differential scope differs")
            require(next(x for x in extraction["files"] if x["path"]=="filter6.dfa")["sha256"]==value["base/filter6.dfa"]["sha256"],
                    "extraction fingerprint differs")
            require(all(receipt["files"][p]==value[p] for p in set(receipt["files"]) & set(value)),
                    "differential original receipt identities differ")
            missing=set()
            for p,x in value.items():
                require(rel(p),"unsafe differential path")
                candidates=([PREFIX+"native/EXTRACTION.json"] if p=="base/EXTRACTION.json" else
                            [PREFIX+"native/"+p,PREFIX+"native/differential_logs/"+p])
                match=next((q for q in candidates if (root/q).is_file()),None)
                if match:
                    live_result(root,rows,check,name,match,x["sha256"],x["bytes"],historical=p)
                elif p in a:
                    archive_result(rows,name,p,"native/RECOVERY_SMALL.tar.gz",a[p],x["sha256"],x["bytes"])
                else:
                    require(p in LOCAL_DIFFERENTIAL,"unexpected missing differential payload: "+p)
                    missing.add(p)
                    recorded(rows,name,p,x["sha256"],x["bytes"],"historical-differential-local-inventory",
                             "Exact original local test inventory hash retained; bytes absent from checkout and native recovery archive. Not verified or newly executed.",sub)
            require(missing<=LOCAL_DIFFERENTIAL,"unknown differential custody gap")
        elif sub.endswith("native-source-data-manifest.json"):
            for p,x in value.items():
                require(p.startswith("/tmp/p196-r532/"),"unknown original native workspace")
                q=p.removeprefix("/tmp/p196-r532/")
                if q=="native/search/round000.initial.dfa":
                    q="evidence/quotient-instance-evidence/original.dfa"
                elif q.startswith("quotient-instance-evidence/"):
                    q="evidence/"+q
                require(rel(q),"unsafe retained native source path")
                live_result(root,rows,check,name,PREFIX+q,x["sha256"],x["bytes"],historical=p)
        elif sub.endswith("dependency-source-object-manifest.json"):
            _,a,c=accepted_archive(root)
            for mod,x in value.items():
                require(x["source_path"]==mod.replace(".","/")+".lean" and all(isinstance(i,str) for i in x["imports"]),
                        "historical module/source identity differs")
                if mod in SUPPORT_MODULES:
                    m=c["accepted_modules"][mod]
                    for field,key in (("source","source_path"),("object","object_path")):
                        p=m[key]
                        archive_result(rows,name,mod+":"+field,"RECOVERY_MANIFEST.json",a[p],x[field+"_sha256"],x[field+"_bytes"])
                else:
                    live_result(root,rows,check,name,"lean/"+x["source_path"],x["source_sha256"],x["source_bytes"])
                    recorded(rows,name,mod+".olean",x["object_sha256"],x["object_bytes"],"historical-cached-dependency-object",
                             "Original dependency cache fingerprint; not a retained accepted-object carrier or freshly replayed proof.",sub)
        else:
            raise ValueError("unexpected exact current-mask manifest")
        return {"path":name,"schema":schema,"status":"inspected","file_count":len(rows)-start,
                "historical_unavailable_count":sum(r["status"]=="recorded-historical-unavailable-bytes" for r in rows[start:]),
                "note":"Retained bytes rehashed; explicit unavailable local/cache inventory records are not byte-verified. No native search/replay or proof promotion."}
    except (ValueError,KeyError,TypeError,OSError,tarfile.TarError,StopIteration) as error:
        return {"path":name,"schema":schema,"status":"needs-schema-review","errors":[str(error)]}
