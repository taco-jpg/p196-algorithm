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

BOOTSTRAP_PIN={"bytes":3354,"sha256":"35bc4861dd6b0df898b86f7381a39ceaa2243eb2662def2b3bf3d36f4b2e82e9","git_blob":"3885264ce47366e91e5512fbde770d7d1b29f0a3"}
def bootstrap():
    path=Path(__file__).with_name("existence_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact completed-prefix bootstrap")
    spec=importlib.util.spec_from_file_location("completed_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,R2,X2=B.C,B.P,B.S,B.R2,B.X2

import argparse

NATIVE_PIN={"bytes":32453,"sha256":"776bdf7755d728cca6225b6d5457b83daf2e8f5b6adeeded31e9e8ec1647414b","git_blob":"9c514009c9e4cc24c0f7cd0a60dbfae2f2978e6a"}
CORE_PIN={"bytes":32699,"sha256":"31d87b8a357f7f3e9290f5a9ea62d6178bc3ffb30a64fcc2399adf51caf1cfa5","git_blob":"15f20497597e4ff7d7aa79dfdd6e30e3206ad090"}
N=B.local_module("existence_native.py",NATIVE_PIN)
R=B.local_module("existence_core.py",CORE_PIN)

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
