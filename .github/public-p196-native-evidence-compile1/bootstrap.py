#!/usr/bin/env python3
"""Fetch only three exact immutable source fixtures for the DATA-only custody."""
from pathlib import Path
import base64
import hashlib
import json
import os
import stat
import sys
import time
import urllib.request

BASE=Path(os.environ["RUNNER_TEMP"]).resolve()
ROOT=BASE/"public-inspection-custody-source"
MAP=BASE/"public-inspection-custody-map.json"
MAP_PIN=json.loads(os.environ["PUBLIC_INSPECTION_CUSTODY_MAP_PIN"])
RECEIPT=BASE/"public-inspection-custody-source-receipt.json"
CAP=1048576
TOTAL_CAP=2097152
EXPECTED_NAMES={"recover_public_inspection.py","test_public_inspection.py","configuration.json"}


def need(ok,label):
    if not ok:raise ValueError(label)


def identity(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
      "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}


def write(path,raw):
    need(len(raw)<=CAP,"FINITE_SOURCE_FILE")
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as out:
        out.write(raw);out.flush();os.fsync(out.fileno())
    st=path.lstat()
    need(stat.S_ISREG(st.st_mode) and st.st_nlink==1 and st.st_size==len(raw)
         and identity(path.read_bytes())==identity(raw),"WHOLE_SOURCE_READBACK")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        return None


def main():
    need(not os.path.lexists(ROOT),"FRESH_PRIVATE_SOURCE_DIRECTORY")
    ROOT.mkdir(mode=0o700)
    raw=MAP.read_bytes();need(len(raw)<=10000 and identity(raw)==MAP_PIN,"WHOLE_SOURCE_MAP")
    mapping=json.loads(raw.decode("utf-8"))
    need(mapping["schema"]=="p196.public-inspection-artifact-custody.files.v1"
         and mapping["repository"]=="taco-jpg/p196-algorithm" and mapping["file_count"]==3
         and len(mapping["files"])==3 and {r["path"] for r in mapping["files"]}==EXPECTED_NAMES
         and mapping["owned_cases"]==48 and mapping["source_GETs"]==3
         and mapping["original_Actions_requests"]==0 and mapping["bootstrap_read_only"] is True
         and mapping["authority"] is None and mapping["production_DATA"] is None,"EXACT_THREE_READONLY_SOURCES")
    token=os.environ.pop("GH_TOKEN")
    need(20<=len(token)<=4096,"BOUNDED_SOURCE_CREDENTIAL")
    opener=urllib.request.build_opener(NoRedirect())
    receipts=[];total=0;deadline=time.monotonic()+100
    try:
        for entry in mapping["files"]:
            need(len(receipts)<3 and time.monotonic()<deadline,"FINITE_ONCE_SOURCE_GET")
            expected=entry["identity"];sha=expected["git_blob"]
            receipt={"path":entry["path"],"identity":expected,"attempts":1,"complete":False}
            receipts.append(receipt)
            url="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+sha
            request=urllib.request.Request(url,method="GET",headers={
                "Authorization":"Bearer "+token,"Accept":"application/vnd.github+json",
                "Accept-Encoding":"identity","X-GitHub-Api-Version":"2022-11-28",
                "User-Agent":"p196-public-inspection-custody-bootstrap-v1"})
            with opener.open(request,timeout=min(20,max(0.1,deadline-time.monotonic()))) as response:
                need(response.code==200 and response.headers.get("Content-Encoding","identity").lower()
                     in ("","identity"),"EXACT_IMMUTABLE_SOURCE_RESPONSE")
                wire=response.read(CAP+1)
            total+=len(wire)
            need(len(wire)<=CAP and total<=TOTAL_CAP and time.monotonic()<deadline,"FINITE_SOURCE_DELIVERY")
            value=json.loads(wire.decode("utf-8"))
            need(value.get("sha")==sha and type(value.get("size")) is int
                 and value["size"]==expected["bytes"] and value.get("encoding")=="base64"
                 and isinstance(value.get("content"),str),"TYPED_SOURCE_BLOB")
            encoded=value["content"].replace("\r","").replace("\n","")
            need(len(encoded)<=4*((expected["bytes"]+2)//3),"FINITE_SOURCE_BASE64")
            body=base64.b64decode(encoded.encode("ascii"),validate=True)
            need(identity(body)==expected,"WHOLE_SOURCE_IDENTITY")
            write(ROOT/entry["path"],body)
            receipt.update(complete=True,wire_identity=identity(wire))
        need(sum(r["identity"]["bytes"] for r in receipts)==mapping["total_bytes"],"COMPLETE_SOURCE_BYTES")
    finally:
        write(RECEIPT,(json.dumps({"schema":"p196.public-inspection-artifact-custody.source-receipt.v1",
          "map":MAP_PIN,"requests":receipts,"response_bytes":total,"retry_requests":0,
          "original_Actions_requests":0,"ref_updates":0,"native_acceptance":False},
          sort_keys=True,indent=2)+"\n").encode())


if __name__=="__main__":
    main()
