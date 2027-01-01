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

BOOTSTRAP_PIN={"bytes":3577,"sha256":"9937980462ef5c29c5deb597ad079db54e4872ebc02fe04db6a1ad6e3095007e","git_blob":"d3d469226b8fda4256be75884ec7f40fcb601fef"}
def bootstrap():
    path=Path(__file__).with_name("resume_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact continuation bootstrap")
    spec=importlib.util.spec_from_file_location("resume_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S=B.C,B.P,B.S

import argparse

NATIVE_PIN={"bytes":32032,"sha256":"7173ec4b77482b2466c5bbdea4768a5c76f2177f68e0a8dc83ec4ba89ee80efe","git_blob":"0a5b317017ae669e1e6ac0950b551c7eaf1d969a"}
CORE_PIN={"bytes":40541,"sha256":"9b71e225c93be6b470beaf5c6e970bb0dd934b7dbb914882eee5047df6cbcedf","git_blob":"33ff5117b5f48fc2f6af6754ab99d8f54adeb668"}
N=B.local_module("resume_native.py",NATIVE_PIN)
R=B.local_module("resume_core.py",CORE_PIN)

def make(needs,index,provider):
    C.need(type(index) is int and 3<=index<=36,"Exact current suffix or final stage")
    required=[i for i in S.predecessors(index) if i>=3]
    C.need(isinstance(needs,dict) and set(needs)=={"prefix",*[S.job(i) for i in required]},
           "Exactly the current bridge and current prerequisite jobs")
    value={"schema":"p196.public-full.continuation-delivery.v1",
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
    print(json.dumps({"schema":"p196.public-full.continuation-delivery-summary.v1","index":args.index,
          "receipt":C.file_pin(out,65536),"original_requests":0,"native_acceptance":False},sort_keys=True),flush=True)

if __name__=="__main__":main()
