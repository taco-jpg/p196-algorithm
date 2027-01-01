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

BOOTSTRAP_PIN={"bytes":3465,"sha256":"cbb9d3effb2a6bc390f5ab8e9286fbd8b07d66bb5df3be471ae7367c13df920e","git_blob":"c74147097f82d0fb591730b35a4619119d9af40c"}
def bootstrap():
    path=Path(__file__).with_name("completed_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact completed-prefix bootstrap")
    spec=importlib.util.spec_from_file_location("completed_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,R2,X2=B.C,B.P,B.S,B.R2,B.X2

import argparse

NATIVE_PIN={"bytes":28203,"sha256":"5e8948de01d7811f1316dc67f3e0d7e5f2ffa6e853ef1e46da93cea0328542cf","git_blob":"a14c9c20e0992e61db11abb875708c7a701953b4"}
CORE_PIN={"bytes":35521,"sha256":"33ea05275c287f6ee38408be2322ca0b892048360e596809dfbf62ac6ac1ada8","git_blob":"922b34c7172d2199e49e4d24b2924de6944e637f"}
N=B.local_module("completed_native.py",NATIVE_PIN)
R=B.local_module("completed_core.py",CORE_PIN)

def make(needs,index,provider):
    C.need(type(index) is int and 4<=index<=36,"Exact current suffix or final stage")
    required=[i for i in S.predecessors(index) if i>=4]
    C.need(isinstance(needs,dict) and set(needs)=={"prefix",*[S.job(i) for i in required]},
           "Exactly the current bridge and current prerequisite jobs")
    value={"schema":"p196.public-full.completed-run2-delivery.v1",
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
    print(json.dumps({"schema":"p196.public-full.completed-run2-delivery-summary.v1","index":args.index,
          "receipt":C.file_pin(out,65536),"original_requests":0,"native_acceptance":False},sort_keys=True),flush=True)

if __name__=="__main__":main()
