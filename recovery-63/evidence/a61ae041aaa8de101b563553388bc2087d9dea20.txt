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

BOOTSTRAP_PIN={"bytes":3330,"sha256":"7a505d27b2431f010e1ad41ea09abd71e116d92aefa9e04bcc30fbf5ad81f6e5","git_blob":"36f87d048625682f42ac332f377033cb5acf69d1"}
def bootstrap():
    path=Path(__file__).with_name("common04_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact completed-prefix bootstrap")
    spec=importlib.util.spec_from_file_location("completed_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,R2,X2=B.C,B.P,B.S,B.R2,B.X2

import argparse

NATIVE_PIN={"bytes":28199,"sha256":"f918b520be8cec73c07a61b72eaaa5123140455b224f88a045eda8072c1d8ed7","git_blob":"ea1915d5b219e36575275d0c5a8be4668d512e80"}
CORE_PIN={"bytes":35877,"sha256":"46bb0423ec814172fdbb01477739cf4ce0e41bdd6a6820551f671b72f3a8aced","git_blob":"1bf80cfd984cf2dc8218f2c882381fb839de4cbc"}
N=B.local_module("common04_native.py",NATIVE_PIN)
R=B.local_module("common04_core.py",CORE_PIN)

def make(needs,index,provider):
    C.need(type(index) is int and 5<=index<=36,"Exact current suffix or final stage")
    required=[i for i in S.predecessors(index) if i>=5]
    C.need(isinstance(needs,dict) and set(needs)=={"prefix",*[S.job(i) for i in required]},
           "Exactly the current bridge and current prerequisite jobs")
    value={"schema":"p196.public-full.completed-run3-delivery.v1",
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
    print(json.dumps({"schema":"p196.public-full.completed-run3-delivery-summary.v1","index":args.index,
          "receipt":C.file_pin(out,65536),"original_requests":0,"native_acceptance":False},sort_keys=True),flush=True)

if __name__=="__main__":main()
