#!/usr/bin/env python3
"""Retire only this task's temporary ref after exact ancestry and job checks."""
import argparse
import base64
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess

REPO="taco-jpg/p196-algorithm"
BRANCH="research/direct196-a-main-publication-5c8c105226cc"
REF="refs/heads/"+BRANCH

def require(ok,message):
    if not ok:
        raise ValueError(message)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    require(os.environ["GITHUB_REF"]=="refs/heads/main","retirement requires main publication")
    head=subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()
    require(head==os.environ["GITHUB_SHA"] and re.fullmatch(r"[0-9a-f]{40}",head),"exact main checkout")
    receipt={"schema":1,"status":"STARTED","main_commit":head,"branch":BRANCH,
             "run_id":os.environ["GITHUB_RUN_ID"],"refs_other_than_owned_temporary_changed":False}
    a.out.write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    reader_path=Path("calculation/x07_adaptive_collision/restore_accepted_objects.py")
    import hashlib
    require(hashlib.sha256(reader_path.read_bytes()).hexdigest()==
            "b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b","original API reader")
    spec=importlib.util.spec_from_file_location("original_reader",reader_path)
    reader=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    base="https://api.github.com/repos/"+REPO
    info=json.loads(reader.get(base+"/git/ref/heads/"+BRANCH))
    tip=info["object"]["sha"]
    require(info["ref"]==REF and re.fullmatch(r"[0-9a-f]{40}",tip),"owned ref identity")
    subprocess.run(["git","merge-base","--is-ancestor",tip,head],check=True)
    runs=json.loads(reader.get(base+"/actions/runs?branch="+BRANCH+"&per_page=100"))
    require(runs["total_count"]==len(runs["workflow_runs"]),
            "incomplete publishing-run page; retirement fails closed")
    require(all(r["status"]=="completed" for r in runs["workflow_runs"]
                if r["head_branch"]==BRANCH),"owned publication jobs still running")
    again=json.loads(reader.get(base+"/git/ref/heads/"+BRANCH))
    require(again["object"]["sha"]==tip,"temporary ref advanced before lease")
    main=json.loads(reader.get(base+"/git/ref/heads/main"))
    current_main=main["object"]["sha"]
    require(re.fullmatch(r"[0-9a-f]{40}",current_main),"live main identity")
    comparison=json.loads(reader.get(base+"/compare/"+tip+"..."+current_main))
    require(comparison["merge_base_commit"]["sha"]==tip and
            comparison["status"] in ("ahead","identical"),"exact tip not preserved on live main")
    receipt["live_main_commit_checked"]=current_main
    receipt.update(expected_temporary_tip=tip,exact_tip_reachable_from_main=True,
                   publishing_jobs_completed=True,status="LEASE_VALIDATED")
    a.out.write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    # The explicit expected object makes deletion atomic against a concurrent push.
    token=base64.b64encode(("x-access-token:"+os.environ["GITHUB_TOKEN"]).encode()).decode()
    environment=dict(os.environ,GIT_CONFIG_COUNT="1",
        GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
        GIT_CONFIG_VALUE_0="AUTHORIZATION: basic "+token)
    command=["git","push","--force-with-lease="+REF+":"+tip,
             "https://github.com/"+REPO+".git",":"+REF]
    done=subprocess.run(command,env=environment,text=True,stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT)
    receipt["returncode"]=done.returncode
    receipt["git_output"]=done.stdout
    a.out.write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    require(done.returncode==0,"exact-lease temporary-ref deletion failed")
    remaining=subprocess.check_output(["git","ls-remote","https://github.com/"+REPO+".git",REF],
                                      env=environment,text=True)
    require(not remaining.strip(),"temporary ref still exists")
    receipt["status"]="RETIRED_EXACT_PRESERVED_TEMPORARY_REF"
    a.out.write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
    print(json.dumps(receipt,sort_keys=True),flush=True)

if __name__=="__main__":
    main()
