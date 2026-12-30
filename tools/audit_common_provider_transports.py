"""Content-bound external common-provider transport readback, not native proof."""
import hashlib
import json
from pathlib import PurePosixPath
import re

PREFIX="research/checkpoints/manager599-g-family-no-predecessor/research607"
PATH=PREFIX+"/ACCEPTED_COMMON_MANIFEST.json"
RECEIPT=PREFIX+"/COMMON_PROVIDER_READBACK_AUDIT.json"
MANIFEST_PIN=("92e211afd6b70de27f079f330c4ccdd106d28c66",
              "2efbb9e18163d71bfd8b822ab2fbc20cb8e1f07db48e198891a5351298523726",40807)
RECEIPT_PIN=("722e4c8b3ac447c2e609af7ff1381ac279167daa",
             "43b84c1b1116aa28adce92fb6b1710a6657fb124babf825aab075f29822366f5",908)


def identity(raw):
    return (hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            hashlib.sha256(raw).hexdigest(),len(raw))


def require(ok,msg):
    if not ok:raise ValueError(msg)


def relative(path):
    return (isinstance(path,str) and bool(path) and PurePosixPath(path).as_posix()==path
            and not PurePosixPath(path).is_absolute() and ".." not in PurePosixPath(path).parts)


def inspect(name,value,rows,*,check,root):
    if name!=PATH:return None
    scope="exact historical external transport with independent immutable Git readback"
    try:
        for path,pin in ((PATH,MANIFEST_PIN),(RECEIPT,RECEIPT_PIN)):
            f=root/path
            require(f.is_file() and not f.is_symlink() and identity(f.read_bytes())==pin,
                    "frozen external transport identity differs: "+path)
        require(json.loads((root/PATH).read_bytes())==value,"parsed frozen manifest differs")
        receipt=json.loads((root/RECEIPT).read_bytes())
        archive=value["archive"];chunks=value["chunks"];members=value["members"]
        require(value["schema"]=="P196SelectedAcceptedCommonProviderCustody/v1"
                and value["status"]=="EXACT_ORIGINAL_BYTES_REPACKAGED_TRANSPORT_ONLY"
                and value["native_calls"]==value["source_or_object_changes"]==0
                and value["module_count"]==13 and value["source_object_trace_files"]==39
                and receipt["schema"]=="p196-manager599-external-common-provider-readback-v1"
                and receipt["manifest_git_blob"]==MANIFEST_PIN[0] and receipt["manifest_sha256"]==MANIFEST_PIN[1]
                and receipt["native_calls"]==0 and receipt["proof_promotion"] is False
                and receipt["all_carrier_raw_archive_member_identities_match"] is True
                and receipt["all_module_source_object_trace_identities_match"] is True,
                "external historical custody scope differs")
        require(len(chunks)==receipt["chunks"]==29 and len(members)==receipt["members"]==46
                and len(value["accepted_F5_module_records"])==receipt["module_triples"]==13
                and receipt["archive_git_blob"]==archive["git_blob"]
                and receipt["archive_sha256"]==archive["sha256"]
                and receipt["archive_bytes"]==archive["bytes"]==7580512,
                "external archive readback counts or identity differ")
        offset=0
        for i,c in enumerate(chunks):
            require(c["index"]==i and c["offset"]==offset and c["encoding"]=="base64-as-utf8"
                    and c["exact_remote_readback"] is True and relative(c["path"])
                    and c["carrier_bytes"]==4*((c["bytes"]+2)//3)
                    and all(re.fullmatch(r"[0-9a-f]{40}",c[k]) for k in ("raw_git_blob","carrier_git_blob"))
                    and all(re.fullmatch(r"[0-9a-f]{64}",c[k]) for k in ("sha256","carrier_sha256")),
                    "external chunk sequence or identity differs")
            offset+=c["bytes"]
            rows.append({"manifest":name,"declared_path":c["path"],"resolved_path":RECEIPT,
                "role":"external-historical-carrier","expected_sha256":c["carrier_sha256"],"bytes":c["carrier_bytes"],
                "status":"recorded-independent-external-readback",
                "detail":"Original immutable remote carrier and decoded raw bytes were independently rehashed in the exact retained readback receipt; carrier is not a required live checkout file."})
        require(offset==archive["bytes"] and value["remote_readback"]["archive_byte_coverage"]==offset,
                "external decoded carrier coverage differs")
        table={x["path"]:x for x in members};require(len(table)==46,"duplicate external member")
        for path,m in table.items():
            require(relative(path) and re.fullmatch(r"[0-9a-f]{40}",m["git_blob"])
                    and re.fullmatch(r"[0-9a-f]{64}",m["sha256"]) and type(m["bytes"]) is int and m["bytes"]>=0,
                    "invalid external member identity")
            rows.append({"manifest":name,"declared_path":path,"resolved_path":RECEIPT,
                "role":"external-historical-archive-member","expected_sha256":m["sha256"],"bytes":m["bytes"],
                "status":"recorded-independent-external-readback",
                "detail":"Member bytes were independently checked in retained external transport readback; no current native proof replay."})
        for m in value["accepted_F5_module_records"]:
            prefix="modules/"+m["module"].replace(".","/")
            for ext,k in ((".lean","source"),(".olean","object"),(".trace","trace")):
                row=table[prefix+ext]
                require(row["git_blob"]==m[k+"_git_blob"] and row["sha256"]==m[k+"_sha256"]
                        and row["bytes"]==m.get(k+"_bytes",row["bytes"]),"external module triple differs")
        check(name,RECEIPT,RECEIPT_PIN[1],RECEIPT_PIN[2],role="transported-file",expected_git_blob=RECEIPT_PIN[0])
        return {"path":name,"schema":scope,"status":"inspected","external_carriers":29,
                "external_members":46,"module_triples":13,
                "note":"Exact prior independent readback retained; external carrier bytes not copied into current main or newly replayed."}
    except (ValueError,KeyError,TypeError,OSError) as error:
        return {"path":name,"schema":scope,"status":"needs-schema-review","errors":[str(error)]}
