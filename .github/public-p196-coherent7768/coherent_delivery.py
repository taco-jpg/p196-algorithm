#!/usr/bin/env python3
"""Exact same-run artifact roles and complete successful old replay-ledger export."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import os
import re

PACKAGE=Path(__file__).resolve().parent
CORE_PIN={'bytes': 43658, 'sha256': 'b61c128aaa518a5c315cb320650d8125f322ccec79085fb0a12f45a29342d556', 'git_blob': '3c419fd0822d761a8a3e7c2a2441251a6e54cb88'}
def core():
    path=PACKAGE/"coherent_core.py"
    if path.is_symlink() or not path.is_file() or path.stat().st_size>1048576:raise ValueError("Ordinary current core")
    raw=path.read_bytes();pin={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if pin!=CORE_PIN:raise ValueError("Exact current delivery core")
    spec=importlib.util.spec_from_file_location("coherent_delivery_core",path);value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value)
    if path.read_bytes()!=raw:raise ValueError("Current core changed during import")
    return value
K=core();C=K.C

def export_old(args):
    C.match(PACKAGE/"configuration.json",{'bytes': 6437, 'sha256': '5d314425ee00b3758e4b851b84e5d60d52cd2e1fdada21637eedda3a6b35c1da', 'git_blob': '048d0cd51cc36992d7d8097c146a47aacaea8b95'},1048576)
    cfg=K.bounded_json(PACKAGE/"configuration.json",1048576)[1]
    C.need(cfg["old_Root_input"]["sha256"]==args.old_root_sha256,"Exact separately pinned old Root")
    evidence=Path(args.evidence).resolve();repo=Path(args.repo).resolve();out=Path(args.out).resolve()
    temporary=Path(os.environ["RUNNER_TEMP"]).resolve()
    C.need(evidence.is_relative_to(temporary) and out==temporary/"coherent-old-ledger.json"
           and not out.exists() and not out.is_symlink(),"Exact external successful ledger export")
    raw,execution=K.bounded_json(evidence/"execution.json")
    C.need(execution.get("schema")=="p196.public-full.completed-run8-execution.v1"
           and execution.get("status")=="PASSED_FIXED_PUBLIC_FULL_NATIVE_GATE"
           and execution.get("final_cleanup")=={"killed":[],"remaining":{}} and execution.get("mode")=="verify"
           and execution.get("Root_acceptance") is None,"Only an actual successful complete old verifier")
    K.same_provider(execution["provider"],dict(os.environ),"verify")
    K.same(execution["Root_input"],cfg["old_Root_input"],"Original execution authority")
    ledger=repo/"lean/.lake/kernel-replay-ok.json";C.match(ledger,execution["fresh_replay_ledger"],K.MANIFEST_CAP)
    data,body=K.bounded_json(ledger)
    _,report=K.bounded_json(evidence/"native/final-verification.json")
    K.same(body,report["phases"]["kernel_replay"]["accepted_module_keys"],"Whole original replay ledger and report")
    C.need(len(body)==7526,"Exactly7526 fresh original keys")
    with out.open("xb") as stream:stream.write(data);stream.flush();os.fsync(stream.fileno())
    C.match(out,execution["fresh_replay_ledger"],K.MANIFEST_CAP)
    print(json.dumps({"schema":"p196.coherent7768.old-ledger-export.v1","ledger":C.file_pin(out),
          "source":execution["snapshot"],"current_replay_credit":0,"original_endpoint_requests":0},sort_keys=True))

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

def output_role(needs,name,id_key,digest_key,artifact_name):
    row=needs[name]
    C.need(isinstance(row,dict) and row.get("result")=="success" and isinstance(row.get("outputs"),dict),
           "Successful exact same-run producer")
    return {"artifact_id":row["outputs"].get(id_key),"artifact_digest":row["outputs"].get(digest_key),"artifact_name":artifact_name}

def main():
    p=argparse.ArgumentParser();p.add_argument("--mode",choices=("compile","verify","export-old"),required=True)
    p.add_argument("--out",required=True);p.add_argument("--manifest-sha256");p.add_argument("--root-sha256")
    p.add_argument("--old-root-sha256",required=True);p.add_argument("--repo");p.add_argument("--evidence")
    args=p.parse_args()
    if args.mode=="export-old":
        C.need(args.repo is not None and args.evidence is not None,"Whole successful original verifier paths")
        export_old(args);return
    global B,N,S,R
    path=PACKAGE/"coherent_bootstrap.py";expected={'bytes': 3771, 'sha256': '7683374de9ac4995a81d7a76b72fe40a8c7c08ba43e54476a330789047830646', 'git_blob': '3f6430b792b2969e1cf359b02f1b7b2b211045d0'}
    C.match(path,expected,1048576)
    spec=importlib.util.spec_from_file_location("coherent_delivery_bootstrap",path);B=importlib.util.module_from_spec(spec);spec.loader.exec_module(B)
    N=B.local_module("coherent_native.py",{'bytes': 38220, 'sha256': '4a19b61c238ab662b822ebb98fcd709f03e33cafd04c02b4725692d321ef3c83', 'git_blob': 'c79f2e83d7911ca1d89d3891d0037cf81a728524'});S=B.S;R=B.R
    _,_,_,root_pin,_,_,_,old_pin=N.read_controls(args)
    raw=os.environ.get("COHERENT_NEEDS","").encode("utf-8")
    C.need(0<len(raw)<=131072,"Complete bounded original needs object")
    needs=C.strict(raw);provider={k:os.environ.get(k) for k in (*K.PROVIDER_KEYS,"GITHUB_JOB")}
    suffix=provider["GITHUB_RUN_ID"]+"-"+provider["GITHUB_RUN_ATTEMPT"]
    row={"schema":"p196.coherent7768.same-run-delivery.v1","stage":args.mode,"provider":provider,
         "Root_input":root_pin,"old_Root_input":old_pin,"original_endpoint_requests":0,
         "old_evidence":output_role(needs,"verify","coherent_evidence_id","coherent_evidence_digest",
                                    "p196-completed-evidence-"+suffix+"-verify")}
    if args.mode=="compile":
        expected={"verify","prefix",*[S.job(i) for i in range(6,36)]}
        C.need(set(needs)==expected,"Exactly old verifier and31 product producers")
        row["old_products"]=make({k:v for k,v in needs.items() if k!="verify"},36,provider)
        ids=[row["old_products"]["bridge"]["artifact_id"],*[r["artifact_id"] for r in row["old_products"]["parts"]]]
        C.need(row["old_evidence"]["artifact_id"] not in ids,"Proof and product IDs are disjoint")
    else:
        C.need(set(needs)=={"verify","coherent_compile"},"Exactly two selected successful predecessor scopes")
        row["coherent_products"]=output_role(needs,"coherent_compile","artifact_id","artifact_digest","p196-coherent7768-"+suffix)
        row["compile_evidence"]=output_role(needs,"coherent_compile","evidence_id","evidence_digest","p196-coherent-evidence-"+suffix+"-compile")
        ids=[row["coherent_products"]["artifact_id"]]
    K.delivery_check(row,provider,args.mode,root_pin,old_pin)
    out=Path(args.out).resolve();temporary=Path(os.environ["RUNNER_TEMP"]).resolve()
    C.need(out==temporary/"coherent-delivery.json" and not out.exists() and not out.is_symlink(),"New external artifact selection")
    C.atomic(out,row,initial=True);output=Path(os.environ["GITHUB_OUTPUT"]);C.regular(output)
    values={"artifact_ids":",".join(ids),"old_evidence_id":row["old_evidence"]["artifact_id"],"old_evidence_name":row["old_evidence"]["artifact_name"]}
    if args.mode=="verify":values.update(compile_evidence_id=row["compile_evidence"]["artifact_id"],compile_evidence_name=row["compile_evidence"]["artifact_name"],product_name=row["coherent_products"]["artifact_name"])
    with output.open("a",encoding="ascii") as stream:
        for name,value in values.items():stream.write(name+"="+value+"\n")
    print(json.dumps({"schema":"p196.coherent7768.delivery-summary.v1","stage":args.mode,"receipt":C.file_pin(out),"original_requests":0,"native_acceptance":False},sort_keys=True))
if __name__=="__main__":main()
