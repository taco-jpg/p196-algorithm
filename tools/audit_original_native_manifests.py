"""Exact Native43 original ZIP manifest custody, pre-entry metadata only."""
import collections
import hashlib
import io
import json
from pathlib import PurePosixPath
import re
import stat
import zipfile

ROOT="research/checkpoints/494839-native43-evidence-52651592740/"
OLD=("6b5af066ddf2cef2e0924e9fa7137c4c712206ce","ac1a79e87ed139cb491e2a2cf7323735c3d358042757c13c1d5bf3b3c19849f9",1815530,16,868,496961120,4)
PINS={
 "PREVIOUS_NATIVE40_MANIFEST.json":OLD,
 "PREVIOUS_NATIVE41_MANIFEST.json":OLD,
 "PREVIOUS_NATIVE42_EXECUTED_MANIFEST.json":OLD,
 "RESTORE_MANIFEST.json":("9f0ae4f096dcb5cdc4016f0b227e3003c11304a7","59455aa28242e090f1539c4b50ea75db90286795bfdd3da7a899a342d14449c7",2000671,163,874,499201136,60),
 "UNACTIVATED_NATIVE42_MANIFEST.json":("66b1739346766cd2f9b573009bca228b9584fd43","79accdd1598e7156e8fee3a069b1b593a98aadfd35d74ef87cc167647f08a26b",2000457,163,874,499201136,60),
}
INDEX_PIN=("79f81b57a6bb72107baab7502f80acd90a1434fc","f9e510ce783324cf39c6ae17a01240eae7ed561d69fd4eab0c3b5161329765e3",708643)
ZIP_PIN=("cff9654d6305586d9f4ebdaece7e744bb986b87c","ddf57d6cdfb5852be6f89ec5883a41ec7ce1324b0bd4a92c1972eef57d3f3e24",12468906)
PROVIDER_OLD={"original_partial_archive_member":62,"retained_gzip_carriers":117,"retained_zlib_base64_chunks":325,"direct_authenticated_git_blob":364}
PROVIDER_NEW=PROVIDER_OLD|{"direct_authenticated_git_blob":370}


def need(ok,msg):
    if not ok:raise ValueError(msg)
def identity(raw):
    return (hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            hashlib.sha256(raw).hexdigest(),len(raw))
def safe(p):
    return (isinstance(p,str) and bool(p) and PurePosixPath(p).as_posix()==p and
            not PurePosixPath(p).is_absolute() and ".." not in PurePosixPath(p).parts)
def digest(v,n):
    return isinstance(v,str) and re.fullmatch(r"[0-9a-f]{"+str(n)+"}",v) is not None
def content_pin(x,git=True):
    return (isinstance(x,dict) and type(x.get("bytes")) is int and x["bytes"]>0 and
            digest(x.get("sha256"),64) and (not git or digest(x.get("git_blob"),40)))
def module(x):
    return isinstance(x,str) and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",x) is not None
def local(root,p,pin):
    need(safe(p),"unsafe retained source path")
    f=root/(ROOT+p)
    need(f.is_file() and not f.is_symlink() and f.resolve().is_relative_to(root.resolve()),"missing retained file: "+p)
    raw=f.read_bytes();need(identity(raw)==pin[:3],"retained identity differs: "+p)
    return raw
def source_key(x):
    return (x["sha256"],x["bytes"])
def verify_metadata(value,pin):
    """Only validate the original pre-entry scope and identity table, not proof results."""
    nsub,nprov,provsize=pin[3:6]
    need(value["schema"]=="P196_NATIVE40_FROZEN16_PARTIAL_CONTINUATION_MANIFEST_V1" and
         value["status"]=="FROZEN_SOURCE_ONLY_AWAITING_ROOT_ACTIVATION" and
         value["repository"]=="taco-jpg/p196-algorithm" and
         value["branch"]=="research/494839-cp126-source-progress" and
         digest(value["inspected_head"],40) and
         value["runtime"]["archive"]["sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe" and
         value["legacy_checkout_archive"]["transport_only"] is True,
         "original Native43 historical pre-entry scope differs")
    subjects=value["subjects"];providers=value["providers"]
    need(len(subjects)==nsub and len(providers)==value["provider_count"]==nprov and
         sum(x["object"]["bytes"] for x in providers)==value["provider_raw_bytes"]==provsize,
         "original selected/provider identity coverage differs")
    sm=[x["module"] for x in subjects];pm=[x["module"] for x in providers]
    need(len(set(sm))==nsub and len(set(pm))==nprov and not set(sm)&set(pm) and
         value["execution_order"]==sm,"duplicate or overlapping original source/provider records")
    for x in subjects:
        need(module(x["module"]) and content_pin(x["source"]) and
             x["relative_source"]==x["module"].replace(".","/")+".lean" and
             isinstance(x["imports"],list) and all(isinstance(i,str) for i in x["imports"]) and
             isinstance(x["audits"],list) and bool(x["audits"]) and all(isinstance(i,str) for i in x["audits"]),
             "malformed subject source receipt")
    expected_status=({"NEW_POST39_SOURCE":16} if nsub==16 else
                     {"MEASURED_REPAIR_FROM_NATIVE41":3,"SOURCE_ONLY_UNINVOKED":155,"MEASURED_REPAIR_FROM_NATIVE39":5})
    need(collections.Counter(x["entry_status"] for x in subjects)==expected_status,
         "original subject status disposition differs")
    need(collections.Counter(x["provider"]["kind"] for x in providers)==(PROVIDER_OLD if nprov==868 else PROVIDER_NEW),
         "original external provider kind partition differs")
    for x in providers:
        need(module(x["module"]) and content_pin(x["source"]) and content_pin(x["object"],False) and
             x["destination"]==x["module"].replace(".","/")+".olean" and
             isinstance(x["imports"],list) and all(isinstance(i,str) for i in x["imports"]),
             "malformed historical provider metadata")
        p=x["provider"];kind=p["kind"]
        if kind=="direct_authenticated_git_blob":
            need(content_pin(p["object_blob"]) and source_key(p["object_blob"])==source_key(x["object"]),
                 "historical direct provider object identity differs")
        elif kind=="original_partial_archive_member":
            need(source_key(p["member_manifest"])==source_key(x["object"]),
                 "historical partial archive provider object identity differs")
        else:
            need(content_pin(p["compressed"],kind=="retained_gzip_carriers") and
                 isinstance(p["parts"],list) and bool(p["parts"]),"historical compressed provider metadata differs")
    return subjects,providers


def inspect(name,value,rows,*,check,root):
    if not name.startswith(ROOT+"originals/"):return None
    member=name.removeprefix(ROOT+"originals/")
    if member not in PINS:return None
    pin=PINS[member];scope="exact original Native43 ZIP pre-entry manifest custody; cached providers historical metadata only"
    try:
        manifest=local(root,"originals/"+member,pin)
        need(json.loads(manifest)==value,"parsed exact frozen manifest differs")
        subjects,providers=verify_metadata(value,pin)
        index=json.loads(local(root,"FILE_INDEX.json",INDEX_PIN))
        need(index["root"]==ROOT.rstrip("/") and index["file_count"]==len(index["files"])==1354 and
             index["original_file_count"]==1347 and index["original_uncompressed_bytes"]==41309768,
             "original Native43 file index scope differs")
        ziprows=[x for x in index["files"] if "zip_member" in x]
        bypath={x["path"]:x for x in ziprows}
        need(len(bypath)==len(ziprows)==1347,"duplicate or missing declared original ZIP member")
        r=bypath["originals/"+member]
        need((r["git_blob"],r["sha256"],r["bytes"])==pin[:3] and
             r["zip_member"]["original_zip_name"]==member,"original manifest index identity differs")
        byid=collections.defaultdict(list)
        for x in ziprows:byid[source_key(x)].append(x)
        retained=[x for x in subjects if source_key(x["source"]) in byid]
        need(len(retained)==pin[6] and not any(source_key(x["source"]) in byid or source_key(x["object"]) in byid for x in providers),
             "original retained subject/external provider partition differs")
        archive=local(root,"original_artifact.zip",ZIP_PIN)
        with zipfile.ZipFile(io.BytesIO(archive)) as z:
            names=z.namelist()
            need(len(names)==len(set(names)) and member in names,"original ZIP member ambiguity")
            verified_count=0
            def member_check(row):
                nonlocal verified_count
                zrow=row["zip_member"];zn=zrow["original_zip_name"]
                need(safe(zn) and zn in names and safe(row["path"]),"unsafe or missing original ZIP member")
                info=z.getinfo(zn)
                need(not info.is_dir() and info.file_size==zrow["declared_bytes"]==row["bytes"]
                     and f"{info.CRC:08x}"==zrow["crc32"] and info.compress_type==zrow["compression"] and
                     not stat.S_ISLNK(info.external_attr>>16),"original ZIP member metadata differs")
                raw=z.read(zn)
                p=(row["git_blob"],row["sha256"],row["bytes"])
                need(identity(raw)==p and local(root,row["path"],p)==raw,"original member byte custody differs: "+zn)
                check(name,ROOT+row["path"],p[1],p[2],role="transported-file",expected_git_blob=p[0])
                rows[-1]["role"]="native43-exact-retained-original-zip-member"
                verified_count+=1
            member_check(r)
            for x in retained:
                candidates=[row for row in byid[source_key(x["source"])] if row["git_blob"]==x["source"]["git_blob"]]
                need(len(candidates)==1,"ambiguous retained selected source Git identity")
                member_check(candidates[0])
        return {"path":name,"schema":scope,"status":"inspected",
                "selected_sources":len(subjects),"retained_selected_sources_rehashed":len(retained),
                "selected_source_fingerprints_only":len(subjects)-len(retained),
                "historical_external_provider_fingerprints":len(providers),
                "provider_payloads_rehashed":False,"native_invocations":0,"proof_promotion":False,
                "verified_retained_manifest_and_source_rows":verified_count,
                "note":"Original archived manifest and its selected source bytes actually retained in the exact ZIP were rehashed. Other selected-source/provider fingerprints remain historical metadata, not verified object bytes or new proof acceptance."}
    except (ValueError,TypeError,KeyError,OSError,zipfile.BadZipFile,RuntimeError) as error:
        return {"path":name,"schema":scope,"status":"needs-schema-review","errors":[str(error)]}
