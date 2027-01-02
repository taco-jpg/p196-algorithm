#!/usr/bin/env python3
"""Offline recovery of the exact retained tail624 ZIP; never extracts its members."""
from __future__ import annotations
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import stat
import sys
import time
import zlib

MANIFEST_PIN = {"bytes":30569,"sha256":"1129c8ceeba39206997b17e144d34ad36eef47babb0e01a84d3063c8b163787b","git_blob":"19f35e30b43baf966714a9873f33af302060a1e5"}
ZIP_PIN = {"bytes":419580692,"sha256":"056f47eb652022fe39992987c42bb1a3768584cc0986818301317707e44943e0","git_blob":"8b5ebe5c6668b6d36d0ebc2eb84b7d78818541e5"}
GZIP_PIN = {"bytes":125048042,"sha256":"0e403970e1a54476bbbf8e03f05bde3a879d97b5d7c62f1f91a2e34a97ab7054","git_blob":"0288834e5841b78fb477cbeb4408cd8caf6c055c"}
CARRIER_MAX = 3 * 1024 * 1024
PART_MAX = 2 * 1024 * 1024
IO_CHUNK = 1024 * 1024
MANIFEST_MAX = 1024 * 1024

class Refusal(ValueError):
    pass

def need(value, label):
    if not value:
        raise Refusal(label)

def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def typed_pin(value):
    need(type(value) is dict and set(value)=={"bytes","sha256","git_blob"}, "Exact identity fields")
    need(type(value["bytes"]) is int and value["bytes"]>=0, "Integer byte count")
    need(type(value["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",value["sha256"]) is not None, "SHA256 spelling")
    need(type(value["git_blob"]) is str and re.fullmatch("[0-9a-f]{40}",value["git_blob"]) is not None, "Git blob spelling")
    return value

def strict_json(raw):
    def pairs(items):
        out={}
        for key,value in items:
            need(key not in out,"Duplicate JSON key")
            out[key]=value
        return out
    def bad_number(value):
        raise Refusal("Non-finite JSON number")
    try:
        return json.loads(raw.decode("utf-8"),object_pairs_hook=pairs,parse_constant=bad_number)
    except (UnicodeDecodeError,json.JSONDecodeError) as exc:
        raise Refusal("Complete strict UTF8 JSON required") from exc

def stable_read(path, maximum):
    flags=os.O_RDONLY|getattr(os,"O_NOFOLLOW",0)|getattr(os,"O_CLOEXEC",0)
    with os.fdopen(os.open(path,flags),"rb") as stream:
        before=os.fstat(stream.fileno())
        need(stat.S_ISREG(before.st_mode),"Regular input file required")
        need(0<=before.st_size<=maximum,"Physical input size bound")
        raw=stream.read(maximum+1)
        after=os.fstat(stream.fileno())
        need(len(raw)<=maximum and len(raw)==before.st_size,"Complete bounded input")
        need((before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns)==
             (after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns),"Stable input file")
    return raw

def load_manifest(path):
    raw=stable_read(path,MANIFEST_MAX)
    need(identity(raw)==MANIFEST_PIN,"Exact selected manifest identity")
    m=strict_json(raw)
    need(type(m) is dict and m.get("schema")=="p196.tail624.original-history-archive.v1","Selected manifest schema")
    need(m.get("status")=="ALL60_CARRIERS_WHOLE_HOSTED_RAW_RESTORATION_REQUIRED","Selected carrier publication status")
    need(m.get("run")=={"id":53321174136,"attempt":1,"artifact_id":18475288908},"Exact original run/artifact identity")
    for key,pin in (("original_zip",ZIP_PIN),("compressed",GZIP_PIN)):
        entry=m[key]
        need(type(entry) is dict and set(entry)==set(pin)|{"whole_git_blob_hosted"},"Whole archive identity shape")
        need({k:entry[k] for k in pin}==pin and entry["whole_git_blob_hosted"] is False,"Exact logical archive pin; no whole-host claim")
    need(m.get("totals")=={"parts":60,"carrier_bytes":166730864,"compressed_bytes":125048042,"original_bytes":419580692},"Complete fixed totals")
    validate_parts(m["parts"],GZIP_PIN["bytes"],60,166730864)
    need(m.get("native_acceptance") is None and m.get("original_program_rerun") is False,"Preservation-only scope")
    return m

def validate_parts(parts, compressed_bytes, count, carrier_bytes):
    need(type(parts) is list and len(parts)==count,"Complete ordered part domain")
    cursor=0
    total_carriers=0
    for index,part in enumerate(parts):
        need(type(part) is dict and set(part)=={"index","path","compressed_start","compressed_end","compressed_bytes","compressed_sha256","carrier"},"Exact part fields")
        need(type(part["index"]) is int and part["index"]==index,"Ordered contiguous part indices")
        need(part["path"]=="archive-parts/part-%03d.b64"%index,"Exact safe part path")
        for key in ("compressed_start","compressed_end","compressed_bytes"):
            need(type(part[key]) is int,"Integer part offsets")
        need(part["compressed_start"]==cursor,"Gap-free compressed ranges")
        need(0<part["compressed_bytes"]<=PART_MAX,"Decoded part bound")
        need(part["compressed_end"]==cursor+part["compressed_bytes"],"Exact part end offset")
        cursor=part["compressed_end"]
        need(cursor<=compressed_bytes,"Compressed aggregate bound")
        need(type(part["compressed_sha256"]) is str and re.fullmatch("[0-9a-f]{64}",part["compressed_sha256"]) is not None,"Decoded part SHA256 spelling")
        carrier=typed_pin(part["carrier"])
        need(carrier["bytes"]==4*((part["compressed_bytes"]+2)//3)+1<=CARRIER_MAX,"Exact bounded base64 carrier length")
        total_carriers+=carrier["bytes"]
    need(cursor==compressed_bytes and total_carriers==carrier_bytes,"Complete ranges and carrier total")

def decode_carrier(raw, part):
    expected=typed_pin(part["carrier"])
    need(len(raw)<=CARRIER_MAX and identity(raw)==expected,"Whole carrier identity")
    need(raw.endswith(b"\n") and raw.count(b"\n")==1,"Exactly one final LF")
    payload=raw[:-1]
    need(len(payload)==4*((part["compressed_bytes"]+2)//3),"Exact encoded length")
    try:
        decoded=base64.b64decode(payload,validate=True)
    except (ValueError,base64.binascii.Error) as exc:
        raise Refusal("Strict base64 required") from exc
    need(base64.b64encode(decoded)==payload,"Canonical base64 padding and spelling")
    need(len(decoded)==part["compressed_bytes"]<=PART_MAX,"Exact decoded part length")
    need(hashlib.sha256(decoded).hexdigest()==part["compressed_sha256"],"Exact decoded part identity")
    return decoded

class Digest:
    def __init__(self, expected):
        self.expected=dict(typed_pin(expected))
        self.total=0
        self.sha256=hashlib.sha256()
        self.git=hashlib.sha1(b"blob "+str(expected["bytes"]).encode("ascii")+b"\0")
    def update(self, chunk):
        need(type(chunk) is bytes,"Binary chunk required")
        need(self.total+len(chunk)<=self.expected["bytes"],"Declared complete output size overrun")
        self.total+=len(chunk)
        self.sha256.update(chunk)
        self.git.update(chunk)
    def finish(self):
        actual={"bytes":self.total,"sha256":self.sha256.hexdigest(),"git_blob":self.git.hexdigest()}
        need(actual==self.expected,"Complete whole-file identity")
        return actual

def exclusive_file(path):
    flags=os.O_WRONLY|os.O_CREAT|os.O_EXCL|getattr(os,"O_NOFOLLOW",0)|getattr(os,"O_CLOEXEC",0)
    return os.fdopen(os.open(path,flags,0o600),"wb")

def sync(stream):
    stream.flush()
    os.fsync(stream.fileno())

def verify_file(path, expected):
    digest=Digest(expected)
    flags=os.O_RDONLY|getattr(os,"O_NOFOLLOW",0)|getattr(os,"O_CLOEXEC",0)
    with os.fdopen(os.open(path,flags),"rb") as stream:
        info=os.fstat(stream.fileno())
        need(stat.S_ISREG(info.st_mode) and info.st_size==expected["bytes"],"Exact regular whole output")
        while True:
            chunk=stream.read(IO_CHUNK)
            if not chunk:
                break
            digest.update(chunk)
    return digest.finish()

def stream_single_gzip(source, target, compressed_pin, output_pin):
    """Private bounded primitive; public recovery supplies only the fixed archive pins."""
    compressed=Digest(compressed_pin)
    output=Digest(output_pin)
    inflater=zlib.decompressobj(16+zlib.MAX_WBITS)
    while True:
        chunk=source.read(IO_CHUNK)
        if not chunk:
            break
        compressed.update(chunk)
        need(not inflater.eof,"Trailing bytes after gzip member")
        pending=chunk
        while True:
            # One extra byte detects an overrun before it can be written.
            limit=min(IO_CHUNK,output.expected["bytes"]-output.total+1)
            prior_pending=len(pending)
            decoded=inflater.decompress(pending,limit)
            pending=inflater.unconsumed_tail
            need(not inflater.unused_data,"Extra gzip member or trailing data")
            output.update(decoded)
            if decoded:
                target.write(decoded)
            if inflater.eof:
                need(not pending,"Unconsumed compressed data after EOF")
                break
            if pending:
                need(len(pending)<prior_pending or decoded,"Gzip decoder made no progress")
                continue
            if len(decoded)==limit:
                pending=b""
                continue
            break
    need(inflater.eof,"Truncated gzip stream")
    need(not inflater.unused_data and not inflater.unconsumed_tail,"Complete single gzip member")
    return compressed.finish(),output.finish()

def publish_verified(temporary, final):
    """Hard-link publication refuses an existing target; never overwrites it."""
    os.link(temporary,final,follow_symlinks=False)
    temporary.unlink()

def write_json_new(path, value):
    raw=(json.dumps(value,sort_keys=True,indent=2,ensure_ascii=True)+"\n").encode("ascii")
    with exclusive_file(path) as stream:
        stream.write(raw)
        sync(stream)
    return identity(raw)

def recover(manifest_path, carrier_root, output_directory):
    started=time.monotonic()
    manifest_path=Path(manifest_path).absolute()
    carrier_root=Path(carrier_root).absolute()
    output_directory=Path(output_directory).absolute()
    m=load_manifest(manifest_path)
    source_pin=identity(stable_read(Path(__file__),MANIFEST_MAX))
    part_directory=carrier_root/"archive-parts"
    need(part_directory.is_dir() and not part_directory.is_symlink(),"Real carrier directory")
    expected_names={"part-%03d.b64"%i for i in range(60)}
    need({p.name for p in part_directory.iterdir()}==expected_names,"All60 and only60 carrier files")
    need(output_directory.parent.is_dir(),"Existing destination parent required")
    need(not os.path.lexists(output_directory),"Destination must be absent; overwrite refused")
    space=os.statvfs(output_directory.parent)
    need(space.f_bavail*space.f_frsize>=GZIP_PIN["bytes"]+ZIP_PIN["bytes"]+8*IO_CHUNK,"Sufficient local output space")
    output_directory.mkdir(mode=0o700)  # Atomic exclusive ownership, including dangling symlinks.
    stage="carriers"
    part_records=[]
    try:
        gzip_tmp=output_directory/"archive.gzip.part"
        zip_tmp=output_directory/"archive.zip.part"
        compressed=Digest(GZIP_PIN)
        with exclusive_file(gzip_tmp) as stream:
            for part in m["parts"]:
                raw=stable_read(carrier_root/part["path"],CARRIER_MAX)
                decoded=decode_carrier(raw,part)
                need(compressed.total==part["compressed_start"],"Exact current output offset")
                compressed.update(decoded)
                stream.write(decoded)
                part_records.append({"index":part["index"],"path":part["path"],"carrier":identity(raw),
                                     "compressed_start":part["compressed_start"],"compressed_end":part["compressed_end"],
                                     "decoded":identity(decoded)})
            sync(stream)
        compressed_identity=compressed.finish()
        stage="gzip"
        with open(gzip_tmp,"rb") as source,exclusive_file(zip_tmp) as target:
            gzip_recheck,zip_identity=stream_single_gzip(source,target,GZIP_PIN,ZIP_PIN)
            sync(target)
        stage="whole_readback"
        need(verify_file(gzip_tmp,GZIP_PIN)==gzip_recheck==compressed_identity,"Complete gzip second read")
        need(verify_file(zip_tmp,ZIP_PIN)==zip_identity,"Complete ZIP second read")
        gzip_final=output_directory/"original-history-artifact.zip.gz"
        zip_final=output_directory/"original-history-artifact.zip"
        stage="exclusive_publication"
        publish_verified(gzip_tmp,gzip_final)
        publish_verified(zip_tmp,zip_final)
        result={"schema":"p196.tail624.exact-original-archive-restoration.v1",
                "status":"PASS_EXACT_OFFLINE_BYTES_NO_EXTRACTION","reader":source_pin,"manifest":MANIFEST_PIN,
                "run":m["run"],"parts":part_records,"totals":m["totals"],
                "gzip":{"identity":compressed_identity,"local_path":str(gzip_final),"single_member":True,"complete_readback":True},
                "original_zip":{"identity":zip_identity,"local_path":str(zip_final),"complete_readback":True},
                "bounds":{"carrier_bytes":CARRIER_MAX,"decoded_part_bytes":PART_MAX,"io_chunk_bytes":IO_CHUNK,
                          "compressed_total_bytes":GZIP_PIN["bytes"],"decompressed_total_bytes":ZIP_PIN["bytes"]},
                "elapsed_seconds":time.monotonic()-started,"max_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
                "original_endpoint_requests":0,"network_requests":0,"extraction":False,"program_execution":False,
                "source_or_ref_mutation":False,"native_acceptance":None,"history_acceptance":None,
                "qualification":"Exact original byte restoration only. Gzip/ZIP whole Git identities remain logical; hosted base64 carriers provide durable lossless custody."}
        result_identity=write_json_new(output_directory/"RESTORATION.json",result)
        return result,result_identity
    except Exception as exc:
        failure={"schema":"p196.tail624.archive-restoration-refusal.v1","status":"REFUSED",
                 "stage":stage,"exception_type":type(exc).__name__,"message":str(exc),
                 "complete_parts":len(part_records),"manifest":MANIFEST_PIN,
                 "partial_files_retained":True,"accepted_restoration":False,"extraction":False,
                 "original_endpoint_requests":0,"native_acceptance":None,"history_acceptance":None}
        try:
            write_json_new(output_directory/"FAILURE.json",failure)
        except Exception:
            pass
        raise

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest",type=Path,default=Path(__file__).with_name("MANIFEST.json"))
    parser.add_argument("--carrier-root",type=Path,default=Path(__file__).resolve().parent)
    parser.add_argument("--output",type=Path,required=True,help="New absent local directory; existing paths are refused")
    args=parser.parse_args()
    try:
        result,pin=recover(args.manifest,args.carrier_root,args.output)
    except Exception as exc:
        print(json.dumps({"status":"REFUSED","error":type(exc).__name__,"message":str(exc)},sort_keys=True),file=sys.stderr)
        return 1
    print(json.dumps({"status":result["status"],"receipt":pin,"gzip":result["gzip"]["identity"],
                     "original_zip":result["original_zip"]["identity"],"extraction":False},sort_keys=True))
    return 0

if __name__=="__main__":
    sys.exit(main())
