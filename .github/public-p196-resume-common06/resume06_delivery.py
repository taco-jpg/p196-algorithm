#!/usr/bin/env python3
"""Only exact successful products in this run; no historical endpoint access."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import os
import re
PACKAGE=Path(__file__).resolve().parent
BOOTSTRAP_PIN={'bytes': 2337, 'sha256': '86bb5a0e8e5cb112e68ffcbff6711975b444097e411b449a19ba893becff9e91', 'git_blob': '5118665314bed07464103e1103c5a34a0ea2d4ac'}
def bootstrap():
    p=PACKAGE/"resume06_bootstrap.py";raw=p.read_bytes()
    actual={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if p.is_symlink() or actual!=BOOTSTRAP_PIN:raise ValueError("Whole current delivery bootstrap")
    spec=importlib.util.spec_from_file_location("resume_delivery_bootstrap",p);value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,S=B.C,B.S
def select(index,needs,provider):
    C.need(type(index) is int and 6<=index<=S.BATCHES,"Only30 remaining batches and final verifier")
    required=[i for i in S.predecessors(index) if i>=6];jobs=["retained",*[S.job(i) for i in required]]
    C.need(type(needs) is dict and set(needs)==set(jobs),"Complete exact current needs domain")
    rows=[];seen=set()
    for job,part in zip(jobs,[None,*required]):
        row=needs[job];C.need(type(row) is dict and row.get("result")=="success" and type(row.get("outputs")) is dict,"Only successful current prerequisites")
        outputs=row["outputs"];C.need(set(outputs)=={"artifact_id","artifact_digest"},"Exact current artifact outputs")
        identity=outputs["artifact_id"];digest=outputs["artifact_digest"]
        C.need(type(identity) is str and re.fullmatch(r"[1-9][0-9]*",identity) and identity not in seen
           and type(digest) is str and re.fullmatch(r"[0-9a-f]{64}",digest),"Unique complete actual artifact identity")
        seen.add(identity)
        name=("p196-common06-prefix-"+provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]) if part is None else S.artifact_name(provider,part)
        rows.append({"partition":part,"producer_job":job,"artifact_id":identity,"artifact_digest":digest,"artifact_name":name})
    return {"schema":"p196.resume06.same-run-artifact-delivery.v1","repository":provider["GITHUB_REPOSITORY"],
      "head":provider["GITHUB_SHA"],"run_id":provider["GITHUB_RUN_ID"],"attempt":provider["GITHUB_RUN_ATTEMPT"],"bridge":rows[0],"parts":rows[1:]}
def main():
    parser=argparse.ArgumentParser();parser.add_argument("--index",type=int,required=True);parser.add_argument("--out",required=True);args=parser.parse_args()
    provider={k:os.environ.get(k) for k in ("GITHUB_REPOSITORY","GITHUB_SHA","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT")}
    C.need(provider["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm" and re.fullmatch(r"[0-9a-f]{40}",provider["GITHUB_SHA"] or "")
       and all(re.fullmatch(r"[1-9][0-9]*",provider[k] or "") for k in ("GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT")),"Actual delivery provider")
    raw=os.environ.get("PUBLIC_RESUME_NEEDS","");C.need(len(raw.encode())<=65536,"Bounded complete needs JSON")
    result=select(args.index,C.strict(raw.encode()),provider);target=Path(args.out)
    C.need(target.resolve().is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve()),"Owned current delivery path")
    C.atomic(target,result,initial=True)
    with open(os.environ["GITHUB_OUTPUT"],"a",encoding="ascii") as stream:
        stream.write("artifact_ids="+",".join(r["artifact_id"] for r in [result["bridge"],*result["parts"]])+"\n")
    print(json.dumps({"schema":result["schema"],"parts":len(result["parts"]),"bridge":result["bridge"]["artifact_id"],
                      "delivery":C.file_pin(target),"native_acceptance":False},sort_keys=True))
    return 0
if __name__=="__main__":raise SystemExit(main())
