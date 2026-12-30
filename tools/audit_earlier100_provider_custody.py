"""Exact carried provider/archive bytes, not active build admission."""
import base64
import gzip
import hashlib
import io
import json
from pathlib import PurePosixPath
import tarfile

PRE="research/checkpoints/earlier100-second-column/recovery/PREBUILT_PROVIDER_MANIFEST607.json"
PRE_RECEIPT="research/checkpoints/earlier100-second-column/recovery/PREBUILT_PROVIDER_READBACK_AUDIT.json"
COMMON="research/checkpoints/earlier100-u18-f5-607/cache-export/common-provider-custody/MANIFEST.json"
ZIP="research/checkpoints/earlier100-u18-f5-607/cache-export/custody/MANIFEST.json"
FIVE="research/checkpoints/publisher630-root516-five-original-objects/FIVE_CARRIER_MANIFEST.json"
PINS={
 PRE:("d7d88d394c41715112c1bed6f609822f6ebf7fd7","d61a5c6c47d79794b6ff0980a3a276b8291676fae4538133025eb147831a73f1",4489),
 PRE_RECEIPT:("be59ea234a93420b6a3050493233bce87922520d","fce1f86e18ba59ab1a6a66518b1f2396cb08fa837351a3306cfef0dad597c7d5",1800),
 COMMON:("92e211afd6b70de27f079f330c4ccdd106d28c66","2efbb9e18163d71bfd8b822ab2fbc20cb8e1f07db48e198891a5351298523726",40807),
 ZIP:("610619af095be04e78022d11951da93fa2f8cd43","d294c3340688b70ccc7ad7b048c06fb866e959aab764764a527b1c7022163d2d",25545),
 FIVE:("2bd1ec7c99ddae1c9a7fb19d4086ba5acebb49c2","a8de1d042c61b2e67232205c019649db047a44ea05c4be218c4fb5449e711821",15132),
}


def ident(b):
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),hashlib.sha256(b).hexdigest(),len(b)


def require(ok,msg):
    if not ok:raise ValueError(msg)


def path_ok(p):
    return (isinstance(p,str) and p and not PurePosixPath(p).is_absolute()
            and ".." not in PurePosixPath(p).parts and PurePosixPath(p).as_posix()==p)


def raw_at(root,path):
    require(path_ok(path),"unsafe retained path")
    p=root/path
    require(p.is_file() and not p.is_symlink(),"missing retained byte payload: "+path)
    return p.read_bytes()


def ensure(root,path,pin):
    raw=raw_at(root,path)
    require(ident(raw)==pin,"retained payload identity differs: "+path)
    return raw


def row(rows,name,path,raw,role):
    g,h,n=ident(raw)
    rows.append(dict(manifest=name,declared_path=path,resolved_path=path,
                     role=role,expected_sha256=h,actual_sha256=h,bytes=n,
                     status="verified",detail="Exact pinned retained byte identity; no native proof execution."))


def carrier_chunks(name,value,rows,root):
    parts=[];offset=0;parent=PurePosixPath(name).parent
    for i,c in enumerate(value["chunks"]):
        require(c["index"]==i and c["offset"]==offset and c["encoding"]=="base64-as-utf8"
                and c["exact_remote_readback"] is True and path_ok(c["path"]),
                "carrier order, encoding or locator differs")
        p=(parent/c["path"]).as_posix()
        raw=ensure(root,p,(c["carrier_git_blob"],c["carrier_sha256"],c["carrier_bytes"]))
        decoded=base64.b64decode(raw,validate=True)
        require(ident(decoded)==(c["raw_git_blob"],c["sha256"],c["bytes"]),"decoded carrier bytes differ: "+p)
        row(rows,name,p,raw,"historical-encoded-carrier")
        parts.append(decoded);offset+=len(decoded)
    return b"".join(parts)


def prebuilt(name,value,rows,root):
    rraw=ensure(root,PRE_RECEIPT,PINS[PRE_RECEIPT]);r=json.loads(rraw)
    require(value["schema"]=="p196-prebuilt-provider-lookup607-v1" and r["native_calls"]==0
            and r["new_acceptance"] is False and r["manifest"]==dict(zip(("git_blob","sha256","bytes"),PINS[PRE])),
            "prebuilt original scope or readback receipt differs")
    observed=r["verified_original_git_objects"]
    require(len(observed)==len(value["providers"])==3,"prebuilt provider counts differ")
    require(value["target_import_closure"]==[p["module"] for p in value["providers"]],"prebuilt closure differs")
    for i,(p,q) in enumerate(zip(value["providers"],observed)):
        require(p["module"]==q["module"],"provider readback module differs")
        for kind in ("source","object"):
            key=kind+"_git"
            if key not in p:
                require(kind not in q,"unclaimed provider identity added")
                continue
            x=q[kind]
            require(x["git_blob"]==p[key] and x["sha256"]==p.get(kind+"_sha256",x["sha256"])
                    and x["bytes"]==p.get(kind+"_bytes",x["bytes"]),"prebuilt readback identity differs")
            if kind=="source" and i<2:
                path="lean/"+p["module"].replace(".","/")+".lean"
                raw=ensure(root,path,(x["git_blob"],x["sha256"],x["bytes"]))
                row(rows,name,path,raw,"retained-provider-source")
            else:
                rows.append(dict(manifest=name,declared_path=p["module"]+":"+kind,resolved_path=PRE_RECEIPT,
                    role="prior-independent-original-git-readback",expected_sha256=x["sha256"],bytes=x["bytes"],
                    status="recorded-independent-external-readback",
                    detail="Original Git object bytes were independently rehashed in the pinned receipt; not a fresh native check."))
    x=value["optional_separate_supplier"];directory=x["directory"]
    for field,k in (("source_path","source"),("gzip_path","gzip")):
        p=(PurePosixPath(directory)/x[field]).as_posix()
        raw=ensure(root,p,(x[k+"_git"],x[k+"_sha256"],x[k+"_bytes"]))
        row(rows,name,p,raw,"optional-separate-retained-provider")
        if k=="gzip":
            decoded=gzip.decompress(raw);require(ident(decoded)[1:]==(x["object_sha256"],x["object_bytes"]),"optional decoded object differs")
    for fn,key in (("MANIFEST.json","manifest_git"),("RESULT.json","result_git")):
        p=(PurePosixPath(directory)/fn).as_posix();raw=raw_at(root,p)
        require(ident(raw)[0]==x[key],"optional supplier receipt differs")
        row(rows,name,p,raw,"optional-supplier-receipt")
    row(rows,name,PRE_RECEIPT,rraw,"retained-independent-readback-receipt")


def common(name,value,rows,root):
    require(value["schema"]=="P196SelectedAcceptedCommonProviderCustody/v1"
            and value["status"]=="EXACT_ORIGINAL_BYTES_REPACKAGED_TRANSPORT_ONLY"
            and value["native_calls"]==value["source_or_object_changes"]==0
            and len(value["chunks"])==29 and len(value["members"])==46
            and len(value["accepted_F5_module_records"])==value["module_count"]==13,
            "common transport scope differs")
    raw=carrier_chunks(name,value,rows,root);a=value["archive"]
    require(ident(raw)==(a["git_blob"],a["sha256"],a["bytes"]),"common archive identity differs")
    members={}
    with tarfile.open(fileobj=io.BytesIO(raw),mode="r:gz") as tar:
        for member in tar:
            require(member.isfile() and path_ok(member.name) and member.name not in members,"unsafe or duplicate tar member")
            members[member.name]=tar.extractfile(member).read()
    table={x["path"]:x for x in value["members"]}
    require(set(table)==set(members) and len(table)==46,"common archive member coverage differs")
    for p,m in table.items():
        require(ident(members[p])==(m["git_blob"],m["sha256"],m["bytes"]),"common member differs: "+p)
    for m in value["accepted_F5_module_records"]:
        path="modules/"+m["module"].replace(".","/")
        for suffix,kind in ((".lean","source"),(".olean","object"),(".trace","trace")):
            g,h,n=ident(members[path+suffix])
            require(g==m[kind+"_git_blob"] and h==m[kind+"_sha256"] and n==m.get(kind+"_bytes",n),"common module triple differs")


def original_zip(name,value,rows,root):
    require(value["schema"]=="p196-original-actions-artifact-chunk-custody-v1"
            and value["status"]=="ALL_ORIGINAL_ARTIFACT_BYTES_UPLOADED_AND_READ_BACK_EXACTLY"
            and all(value[k]==0 for k in ("native_calls","provider_rebuilds","source_or_object_changes","artifact_rewrites"))
            and len(value["chunks"])==44,"historical original ZIP scope differs")
    raw=carrier_chunks(name,value,rows,root)
    require(ident(raw)[1:]==(value["original_sha256"],value["original_bytes"]),"original ZIP byte identity differs")


def five(name,value,rows,root):
    require(value["schema"]=="p196-five-accepted-object-carriers-v1" and value["complete"] is True
            and value["activation_authority_granted"] is False and value["old70705_status"]=="INTERRUPTED_UNKNOWN"
            and all(value[k]==0 for k in ("native_calls","accepted_provider_rebuilds","accepted_provider_replays","old_controller_invocations"))
            and len(value["objects"])==5,"five-object original scope differs")
    for obj in value["objects"]:
        require(obj["encoding"]=="base64-gzip","five-object encoding differs")
        pieces=[]
        for i,part in enumerate(obj["parts"],1):
            require(part["order"]==i and part["mode"]=="100644" and part["exact_blob_readback"] is True,"object part order or original status differs")
            p=part["path"];raw=ensure(root,p,(part["git_blob_sha1"],part["sha256"],part["bytes"]))
            pieces.append(raw)
            row(rows,name,p,raw,"historical-object-carrier")
        compressed=base64.b64decode(b"".join(pieces),validate=True);c=obj["compressed_object"]
        require(ident(compressed)==(c["git_blob_sha1"],c["sha256"],c["bytes"]),"compressed object differs")
        decoded=gzip.decompress(compressed);d=obj["expected_object"]
        require(ident(decoded)==(d["git_blob_sha1"],d["sha256"],d["bytes"]),"decoded original object differs")


def inspect(name,value,rows,*,root):
    if name not in (PRE,COMMON,ZIP,FIVE):return None
    scope="pinned historical provider transport byte identities"
    try:
        raw=ensure(root,name,PINS[name]);require(json.loads(raw)==value,"parsed pinned manifest differs")
        before=len(rows)
        {PRE:prebuilt,COMMON:common,ZIP:original_zip,FIVE:five}[name](name,value,rows,root)
        return dict(path=name,schema=scope,status="inspected",records=len(rows)-before,
                    note="Original source/object/archive identities verified; no compiler, checker, new admission, or historical acceptance promotion.")
    except (ValueError,KeyError,TypeError,OSError,EOFError,tarfile.TarError) as error:
        return dict(path=name,schema=scope,status="needs-schema-review",errors=[str(error)])
