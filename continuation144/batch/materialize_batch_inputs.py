#!/usr/bin/env python3
"""Materialize one exact finite source-input pack without executing its contents."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import os
import re
import signal
import stat
import sys

SCHEMA="p196.remaining-ledger-batch.input-pack.v1"
PACK_CAP=8388608
INDEX_CAP=1048576
FILE_CAP=16777216
TOTAL_CAP=67108864
MAX_PACKS=8
MAX_FILES=64
SAFE_INTEGER=9007199254740991

def need(value,label):
    if not value:raise ValueError(label)

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}

def complete_pin(value,cap):
    need(isinstance(value,dict) and set(value)=={"bytes","sha256","git_blob"},"PIN_FIELDS")
    need(type(value["bytes"]) is int and 0<=value["bytes"]<=cap,"PIN_BYTES")
    need(isinstance(value["sha256"],str) and re.fullmatch("[0-9a-f]{64}",value["sha256"])
         and isinstance(value["git_blob"],str) and re.fullmatch("[0-9a-f]{40}",value["git_blob"]),"PIN_DIGEST")
    return value

def path(name):
    need(isinstance(name,str) and name and len(name.encode("utf-8"))<=4096
         and "\\" not in name and "\0" not in name,"PATH")
    p=PurePosixPath(name)
    need(not p.is_absolute() and str(p)==name and all(x not in {"",".",".."} for x in p.parts),"RELATIVE_PATH")
    return p.parts

def regular_read(file,cap):
    st=file.lstat()
    need(stat.S_ISREG(st.st_mode) and not file.is_symlink() and st.st_nlink==1 and 0<=st.st_size<=cap,
         "BOUNDED_REGULAR_INPUT")
    with file.open("rb") as stream:raw=stream.read(cap+1)
    need(len(raw)==st.st_size and len(raw)<=cap,"WHOLE_REGULAR_INPUT")
    return raw

def parsed(raw):
    def pairs(items):
        value={}
        for key,item in items:
            need(key not in value,"DUPLICATE_JSON_KEY");value[key]=item
        return value
    return json.loads(raw.decode("utf-8",errors="strict"),object_pairs_hook=pairs,
                      parse_constant=lambda value:(_ for _ in ()).throw(ValueError("NONFINITE_JSON")))

def finite(value):
    if value is None or type(value) in {bool,str}:return
    if type(value) is int:
        need(abs(value)<=SAFE_INTEGER,"EXACT_JSON_INTEGER");return
    if isinstance(value,list):
        for item in value:finite(item)
        return
    if isinstance(value,dict):
        need(all(isinstance(k,str) for k in value),"JSON_KEYS")
        for item in value.values():finite(item)
        return
    raise ValueError("CANONICAL_JSON_TYPES")

def original(row):
    need(isinstance(row,dict) and set(row)=={"path","identity","encoding","body"},"PACK_RECORD_FIELDS")
    path(row["path"]);complete_pin(row["identity"],FILE_CAP)
    if row["encoding"]=="json-pretty2":
        finite(row["body"])
        raw=(json.dumps(row["body"],ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf-8")
    else:
        need(row["encoding"]=="utf8" and isinstance(row["body"],str),"EXACT_PACK_ENCODING")
        raw=row["body"].encode("utf-8",errors="strict")
    need(len(raw)<=FILE_CAP and pin(raw)==row["identity"],"EXACT_ORIGINAL_WHOLE_BODY")
    return raw

def write_new(file,raw):
    flags=os.O_WRONLY|os.O_CREAT|os.O_EXCL
    if hasattr(os,"O_NOFOLLOW"):flags|=os.O_NOFOLLOW
    fd=os.open(file,flags,0o600)
    with os.fdopen(fd,"wb") as stream:stream.write(raw)
    need(regular_read(file,FILE_CAP)==raw,"WRITTEN_WHOLE_READBACK")

def materialize(pack_root,index_raw,index_pin,out):
    need(pin(index_raw)==complete_pin(index_pin,INDEX_CAP),"EXACT_PACK_INDEX")
    index=parsed(index_raw)
    need(index.get("schema")==SCHEMA+".index" and index.get("execution_authority") is None
         and index.get("runtime_result") is None,"INERT_PACK_INDEX")
    files=index.get("files");packs=index.get("packs")
    need(isinstance(files,dict) and 0<len(files)<=MAX_FILES
         and isinstance(packs,list) and 0<len(packs)<=MAX_PACKS,"BOUNDED_PACK_DOMAIN")
    need(index.get("limits")=={"pack_bytes":PACK_CAP,"file_bytes":FILE_CAP,"total_original_bytes":TOTAL_CAP,
         "maximum_packs":MAX_PACKS,"maximum_files":MAX_FILES},"LITERAL_PACK_LIMITS")
    total=0
    for name,value in files.items():
        path(name)
        need(isinstance(value,dict) and set(value)=={"identity","pack","encoding"},"FILE_SELECTOR_FIELDS")
        total+=complete_pin(value["identity"],FILE_CAP)["bytes"]
        need(type(value["pack"]) is int and 0<=value["pack"]<len(packs)
             and value["encoding"] in {"utf8","json-pretty2"},"FILE_SELECTOR")
    need(total<=TOTAL_CAP and index.get("total_original_bytes")==total
         and index.get("total_files")==len(files),"ORIGINAL_TOTAL_BOUND")
    pack_root=Path(pack_root)
    need(pack_root.is_dir() and not pack_root.is_symlink(),"PRIVATE_PACK_DIRECTORY")
    names=set()
    for number,entry in enumerate(packs):
        need(isinstance(entry,dict) and set(entry)=={"file","identity","index","files"},"PACK_SELECTOR_FIELDS")
        need(entry["index"]==number and entry["file"]=="batch-inputs-%02d.json"%number
             and entry["file"] not in names,"EXACT_PACK_FILE")
        names.add(entry["file"]);complete_pin(entry["identity"],PACK_CAP)
        need(entry["files"]==[name for name,value in files.items() if value["pack"]==number],
             "EXACT_ORDERED_PACK_FILE_DOMAIN")
    out=Path(out)
    need(not out.exists() and not out.is_symlink() and out.parent.is_dir()
         and not out.parent.is_symlink(),"FRESH_PRIVATE_OUTPUT")
    out.mkdir(mode=0o700)
    completed={};pack_identities=[]
    for entry in packs:
        raw=regular_read(pack_root/entry["file"],PACK_CAP)
        need(pin(raw)==entry["identity"],"WHOLE_SELECTED_PACK")
        content=parsed(raw)
        need(set(content)=={"schema","index","files"} and content["schema"]==SCHEMA
             and content["index"]==entry["index"] and isinstance(content["files"],list),"PACK_HEADER")
        need([row.get("path") for row in content["files"] if isinstance(row,dict)]==entry["files"]
             and len(content["files"])==len(entry["files"]),"WHOLE_PACK_ROW_DOMAIN")
        for record in content["files"]:
            name=record["path"];selector=files[name]
            need(name not in completed and record["identity"]==selector["identity"]
                 and record["encoding"]==selector["encoding"],"EXACT_UNIQUE_RECORD")
            data=original(record)
            destination=out
            parts=path(name)
            for part in parts[:-1]:
                destination=destination/part
                if not destination.exists():destination.mkdir(mode=0o700)
                need(destination.is_dir() and not destination.is_symlink(),"PRIVATE_PARENT")
            destination=destination/parts[-1]
            write_new(destination,data);completed[name]=pin(data)
        pack_identities.append(entry["identity"])
    actual={str(file.relative_to(out)) for file in out.rglob("*") if file.is_file()}
    need(actual==set(files)==set(completed),"EXACT_FINAL_FILE_DOMAIN")
    need(sum(value["bytes"] for value in completed.values())==total,"EXACT_FINAL_TOTAL")
    return {"schema":SCHEMA+".receipt","status":"ALL_ORIGINAL_BYTES_RESTORED",
            "index":index_pin,"packs":pack_identities,"files":completed,
            "total_files":len(completed),"total_original_bytes":total,
            "contents_executed":False,"network_requests":0,"Git_commands":0,
            "native_commands":0,"execution_authority":None,"production_DATA":None}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--pack-dir",required=True);parser.add_argument("--index",required=True)
    parser.add_argument("--index-sha256",required=True);parser.add_argument("--out",required=True)
    parser.add_argument("--receipt",required=True);args=parser.parse_args()
    need(re.fullmatch("[0-9a-f]{64}",args.index_sha256),"SELECTED_INDEX_SHA256")
    raw=regular_read(Path(args.index),INDEX_CAP);expected=pin(raw)
    need(expected["sha256"]==args.index_sha256,"SELECTED_INDEX_WHOLE_SHA256")
    result=materialize(Path(args.pack_dir),raw,expected,Path(args.out))
    receipt=(json.dumps(result,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode("utf-8")
    need(len(receipt)<=INDEX_CAP,"BOUNDED_RECEIPT")
    write_new(Path(args.receipt),receipt)
    print(json.dumps({"status":result["status"],"files":result["total_files"],"receipt":pin(receipt)},sort_keys=True))
    return 0

if __name__=="__main__":
    sys.dont_write_bytecode=True
    try:raise SystemExit(main())
    except Exception as exc:
        print(json.dumps({"status":"REFUSED","type":type(exc).__name__,"message":str(exc),
                          "contents_executed":False,"production_DATA":None}),file=sys.stderr)
        raise SystemExit(1)
