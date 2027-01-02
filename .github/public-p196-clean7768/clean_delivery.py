#!/usr/bin/env python3
"""Clean-only same-run product delivery; no original artifact selector exists."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import os
import re
BOOTSTRAP_PIN = {'bytes': 3141, 'sha256': 'ede0f3e5d344f1e27611235fcdf36cda3a888b933843c76635dbf9e793168721', 'git_blob': '852e5014bcff4f8496aed3ed5ff92fbaba4084c3'}
def schedule():
    path=Path(__file__).with_name("clean_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if path.is_symlink() or identity!=BOOTSTRAP_PIN:raise ValueError("Exact clean delivery bootstrap")
    spec=importlib.util.spec_from_file_location("clean_delivery_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value.S
def main():
    parser=argparse.ArgumentParser();parser.add_argument("--index",type=int,required=True)
    parser.add_argument("--out",required=True);args=parser.parse_args();S=schedule();C=S.C
    C.need(type(args.index) is int and 0<=args.index<=S.BATCHES,"Finite current delivery stage")
    raw=os.environ.get("PUBLIC_SHARED_NEEDS","{}").encode()
    C.need(len(raw)<=65536,"Finite complete Actions predecessor outputs")
    needs=C.strict(raw);indices=S.predecessors(args.index);provider=dict(os.environ)
    C.need(set(needs)=={S.job(i) for i in indices},"Exactly the selected producer jobs")
    value={"schema":"p196.public-full.shared-artifact-delivery.v1",
           "repository":provider["GITHUB_REPOSITORY"],"head":provider["GITHUB_SHA"],
           "run_id":provider["GITHUB_RUN_ID"],"attempt":provider["GITHUB_RUN_ATTEMPT"],"parts":[]}
    ids=[]
    for i in indices:
        row=needs[S.job(i)]
        C.need(row.get("result")=="success" and isinstance(row.get("outputs"),dict),"Completed predecessor job")
        outputs=row["outputs"];identity=outputs.get("artifact_id");digest=outputs.get("artifact_digest")
        C.need(isinstance(identity,str) and re.fullmatch("[1-9][0-9]*",identity)
               and isinstance(digest,str) and re.fullmatch("[0-9a-f]{64}",digest) and identity not in ids,
               "Exact unique predecessor artifact output")
        ids.append(identity);value["parts"].append({"partition":i,"producer_job":S.job(i),"artifact_id":identity,
             "artifact_digest":digest,"artifact_name":S.artifact_name(provider,i)})
    out=Path(args.out).resolve();temporary=Path(provider["RUNNER_TEMP"]).resolve()
    C.need(out.is_relative_to(temporary) and out.parent==temporary and not out.exists()
           and not out.is_symlink(),"New owned delivery receipt")
    C.atomic(out,value,initial=True)
    output=Path(provider["GITHUB_OUTPUT"]);C.regular(output)
    with output.open("a",encoding="ascii") as stream:
        stream.write("artifact_ids="+",".join(ids)+"\n")
    print("PUBLIC_SHARED_DELIVERY "+json.dumps({"index":args.index,"predecessors":indices,
          "receipt":C.file_pin(out,65536),"original_endpoint_requests":0,"native_acceptance":False},sort_keys=True),flush=True)
if __name__=="__main__":main()
