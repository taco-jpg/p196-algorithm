#!/usr/bin/env python3
"""Bind only successful same-current-run bridge and suffix artifacts from exact needs outputs."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat

BOOTSTRAP_PIN={"bytes":3324,"sha256":"44aaf26342b1d3beceaf41c074205c7eea527a0a02c1dd07d9871f8b5eeaa703","git_blob":"f7ec5b00407d11e503e2f5cf708e7c07841b3dce"}
def bootstrap():
    path=Path(__file__).with_name("euler_orders_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact completed-prefix bootstrap")
    spec=importlib.util.spec_from_file_location("completed_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,R2,X2=B.C,B.P,B.S,B.R2,B.X2

import argparse

NATIVE_PIN={"bytes":28143,"sha256":"882f092955fb401bc039d239cc4652fa6939265d21293dacf573e99ff45439fd","git_blob":"05be9974c1e6f2140f9cd37a815accd9dbf883a2"}
CORE_PIN={"bytes":25586,"sha256":"b223fe84653b2ca6b51835e7330b9e1daa028fc0da2cc379b6c521021217a039","git_blob":"f821242e4af98b72049e8bb0ee1341ef798c796a"}
N=B.local_module("euler_orders_native.py",NATIVE_PIN)
R=B.local_module("euler_orders_core.py",CORE_PIN)

def make(needs,index,provider):
    C.need(type(index) is int and 6<=index<=36,"Exact current suffix or final stage")
    required=[i for i in S.predecessors(index) if i>=6]
    C.need(isinstance(needs,dict) and set(needs)=={"prefix",*[S.job(i) for i in required]},
           "Exactly the current bridge and current prerequisite jobs")
    value={"schema":"p196.public-full.completed-run6-delivery.v1",
           "repository":provider["GITHUB_REPOSITORY"],"head":provider["GITHUB_SHA"],
           "run_id":provider["GITHUB_RUN_ID"],"attempt":provider["GITHUB_RUN_ATTEMPT"],"bridge":None,"parts":[]}
    used=set()
    for i in [-1,*required]:
        name="prefix" if i==-1 else S.job(i);row=needs[name]
        C.need(isinstance(row,dict) and row.get("result")=="success"
               and isinstance(row.get("outputs"),dict),"Every exact predecessor job completed successfully")
        outputs=row["outputs"];identity=outputs.get("artifact_id");digest=outputs.get("artifact_digest")
        C.need(isinstance(identity,str) and re.fullmatch("[1-9][0-9]*",identity) and identity not in used
               and isinstance(digest,str) and re.fullmatch("[0-9a-f]{64}",digest),"Unique exact current artifact output")
        used.add(identity)
        item={"partition":i,"producer_job":name,"artifact_id":identity,"artifact_digest":digest,
              "artifact_name":R.bridge_name(provider) if i==-1 else R.fresh_name(provider,i)}
        if i==-1:
            item["custody"]={"artifact_id":outputs.get("custody_artifact_id"),"artifact_digest":outputs.get("custody_artifact_digest"),
                              "artifact_name":R.custody_name(provider)}
            value["bridge"]=item
        else:value["parts"].append(item)
    R.current_delivery(value,{},index,provider)
    return value

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--index",type=int,required=True)
    parser.add_argument("--out",required=True)
    parser.add_argument("--manifest-sha256",required=True)
    parser.add_argument("--root-sha256",required=True)
    args=parser.parse_args()
    N.read_controls(args)
    raw=os.environ.get("PUBLIC_RESUMED_NEEDS","").encode("utf-8")
    C.need(0<len(raw)<=65536,"Complete bounded current needs record")
    value=make(C.strict(raw),args.index,dict(os.environ))
    out=Path(args.out).resolve();temporary=Path(os.environ["RUNNER_TEMP"]).resolve()
    C.need(out.parent==temporary and not out.exists() and not out.is_symlink(),"New exact external current delivery")
    C.atomic(out,value,initial=True)
    output=Path(os.environ["GITHUB_OUTPUT"]);C.regular(output)
    ids=[value["bridge"]["artifact_id"],*[r["artifact_id"] for r in value["parts"]]]
    with output.open("a",encoding="ascii") as stream:stream.write("artifact_ids="+",".join(ids)+"\n")
    print(json.dumps({"schema":"p196.public-full.completed-run6-delivery-summary.v1","index":args.index,
          "receipt":C.file_pin(out,65536),"original_requests":0,"native_acceptance":False},sort_keys=True),flush=True)

if __name__=="__main__":main()
