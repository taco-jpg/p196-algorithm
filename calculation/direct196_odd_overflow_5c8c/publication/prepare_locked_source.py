#!/usr/bin/env python3
"""Prepare one exact current-main descendant after the shared publication lock.

Only immutable Git blobs, a tree and a commit are created remotely. No remote
ref is changed, no generated catalog is copied, and no proof or gate is run.
The original workflow head remains GITHUB_SHA; a separate checked-source
receipt binds the subsequently checked immutable checkout.
"""
from __future__ import annotations
import base64
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.request

ROOT=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(ROOT/"tools"))
import a85_source_context as C
from research_catalog import OUTPUTS
import publish_checked_catalog as P

REPOSITORY="taco-jpg/p196-algorithm"
BRANCH="research/direct196-a-publish-serialized-5c8c105226cc"
RESTORER_SHA="b273c59a22028db0eb28eea855e3b1abfd294a002f6d4cd94a1aef0daba8a11b"

def encoded(value):
    return (json.dumps(value,indent=2,sort_keys=True)+"\n").encode()

def git(*args,data=None,environment=None):
    return subprocess.check_output(["git",*args],cwd=ROOT,input=data,env=environment,
                                   stderr=subprocess.STDOUT,timeout=120)

def post(reader, kind, payload):
    C.require(kind in ("blobs","trees","commits"),"immutable Git API only")
    data=encoded(payload)
    C.require(len(data)<=4*1024*1024,"bounded immutable payload")
    request=urllib.request.Request(
        "https://api.github.com/repos/"+REPOSITORY+"/git/"+kind,
        data=data,method="POST",headers={
            "Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],
            "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
            "Content-Type":"application/json"})
    with urllib.request.build_opener(reader.SafeRedirect()).open(request,timeout=45) as response:
        return json.loads(response.read())

def main():
    workflow=os.environ["GITHUB_SHA"]
    C.require(os.environ["GITHUB_REF"]=="refs/heads/"+BRANCH,"exact owned workflow branch")
    C.require(git("rev-parse","HEAD").decode().strip()==workflow,"original workflow checkout")
    C.require(not git("status","--porcelain=v1","-z"),"source preparation starts clean")
    C.require(int(time.time())<int(os.environ["P196_MAINT_DEADLINE"]),"original budget exhausted")
    out=Path(os.environ["RUNNER_TEMP"])/"direct196-source-preparation"
    C.require(not out.resolve().is_relative_to(ROOT),"preparation artifacts stay outside checkout")
    out.mkdir(parents=True,exist_ok=True)
    receipt={"schema":1,"status":"STARTED","workflow_source_commit":workflow,
             "run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
             "refs_changed":False,"lean_calls":0,"catalog_invocations":0}
    def save():
        (out/"receipt.json").write_bytes(encoded(receipt))
    save()
    original=json.loads((ROOT/C.PLAN).read_bytes())
    old_main=original["expected_main"]
    C.require(re.fullmatch(r"[0-9a-f]{40}",old_main) is not None,"frozen original main")
    C.require(git("rev-parse","HEAD:lean").decode().strip()==P.LEAN_TREE,
              "accepted Lean tree changed")
    proof_raw=(ROOT/C.PREFIX/"verification/publication_A85/official.json").read_bytes()
    C.require(C.digest(proof_raw)==P.PROOF_SHA,"original proof report changed")
    P.check_proof(json.loads(proof_raw))
    for path,wanted in original["checked_input_sha256"].items():
        C.require(C.digest((ROOT/path).read_bytes())==wanted,"reviewed source changed: "+path)
    policy=("AGENTS.md","tools/verify.py","tools/lean_source.py","lean/lean-toolchain",
            "lean/lakefile.toml","lean/lakefile.lean","lean/lake-manifest.json",
            ".github/workflows/verify.yml")
    C.require(not git("diff","--name-only",old_main,workflow,"--",*policy),
              "protected source or proof policy changed")
    delta=C.paths(ROOT,old_main,workflow)
    C.require(delta<=set(original["owned_paths"]) and not (delta & set(OUTPUTS)),
              "unreviewed overlay or generated output in source")
    remote="https://github.com/"+REPOSITORY+".git"
    observed=git("ls-remote","--exit-code",remote,"refs/heads/main").decode().split()
    C.require(len(observed)==2 and observed[1]=="refs/heads/main"
              and re.fullmatch(r"[0-9a-f]{40}",observed[0]) is not None,"exact current main")
    current=observed[0]
    git("fetch","--no-tags","origin",current)
    git("merge-base","--is-ancestor",old_main,current)
    current_tree=git("rev-parse",current+"^{tree}").decode().strip()
    C.require(git("rev-parse",current+":lean").decode().strip()==original["base_lean_tree"],
              "current main Lean changed; coordinate before replacing sources")
    C.require(git("rev-parse",current+":"+C.RETIREMENT).decode().strip()==C.RETIREMENT_QUEUED_BLOB,
              "reviewed retirement queue correction is not yet installed")
    intervening=C.paths(ROOT,old_main,current)
    C.require(intervening<=set(OUTPUTS)|C.HISTORY|{C.RETIREMENT},
              "current main has an unreviewed source change")
    C.require(not (intervening & set(original["owned_paths"])),"current main overlaps owned inputs")
    C.require(not git("diff","--name-only",old_main,current,"--",*policy),
              "current main protected inputs changed")
    wanted={ "lean/"+m.replace(".","/")+".lean" for m in json.loads(proof_raw)["requested_build_modules"] }
    wanted.update({"lean/registry.d/Direct196FullAContinuation.json","lean/registry.d/Direct196Overflow.json"})
    changed_lean=git("diff","--name-status",old_main,workflow,"--","lean").decode().splitlines()
    C.require(set(changed_lean)=={"A\t"+path for path in wanted},
              "source overlay is not the exact 85 additions and two registries")

    prepared_plan=C.expected_plan(original,workflow,current,current_tree,intervening)
    plan_raw=encoded(prepared_plan)
    plan_blob=git("hash-object","-w","--stdin",data=plan_raw).decode().strip()
    entries=[]
    for path in sorted(delta):
        row=git("ls-tree",workflow,"--",path).decode().rstrip("\n").split("\t")
        C.require(len(row)==2 and row[1]==path,"overlay entry missing")
        mode,kind,sha=row[0].split()
        C.require(mode=="100644" and kind=="blob","regular immutable source blobs only")
        entries.append({"path":path,"mode":mode,"type":kind,
                        "sha":plan_blob if path==C.PLAN else sha})
    index=out/"prepared.index"
    C.require(not index.exists(),"one preparation per job")
    environment=dict(os.environ,GIT_INDEX_FILE=str(index))
    git("read-tree",current,environment=environment)
    for entry in entries:
        git("update-index","--add","--cacheinfo",entry["mode"],entry["sha"],entry["path"],
            environment=environment)
    predicted_tree=git("write-tree",environment=environment).decode().strip()
    receipt.update(expected_main=current,expected_main_tree=current_tree,
                   intervening_main_paths=sorted(intervening),overlay_entries=entries,
                   prepared_plan_sha256=C.digest(plan_raw),checked_tree=predicted_tree)
    save()
    (out/"prepared_plan.json").write_bytes(plan_raw)
    helper=ROOT/"calculation/x07_adaptive_collision/restore_accepted_objects.py"
    C.require(C.digest(helper.read_bytes())==RESTORER_SHA,"original safe reader changed")
    spec=importlib.util.spec_from_file_location("original_reader",helper)
    reader=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    result=post(reader,"blobs",{"content":base64.b64encode(plan_raw).decode(),"encoding":"base64"})
    C.require(result["sha"]==plan_blob,"remote prepared plan blob differs")
    result=post(reader,"trees",{"base_tree":current_tree,"tree":entries})
    C.require(result["sha"]==predicted_tree,"remote exact overlay tree differs")
    message=("Prepare checked A85 source on fresh serialized main\n\n"
             "Workflow source: "+workflow+"\nFresh main: "+current+"\n"
             "Original accepted 85 sources/172 audits; no proof or maintenance run here.\n")
    result=post(reader,"commits",{"message":message,"tree":predicted_tree,
                               "parents":[current,workflow]})
    prepared=result["sha"]
    C.require(re.fullmatch(r"[0-9a-f]{40}",prepared) is not None,"remote prepared commit identity")
    receipt.update(checked_source_commit=prepared)
    save()
    git("fetch","--no-tags","origin",prepared)
    C.require(git("rev-parse",prepared+"^{tree}").decode().strip()==predicted_tree,
              "prepared immutable commit tree differs")
    C.verify_tree_context(ROOT,workflow,prepared,current,current_tree,original,OUTPUTS)
    git("checkout","--detach",prepared)
    C.require(not git("status","--porcelain=v1","-z"),"prepared checkout must be clean")
    receipt.update(status="PREPARED_IMMUTABLE_SOURCE")
    save()
    receipt_raw=(out/"receipt.json").read_bytes()
    with open(os.environ["GITHUB_ENV"],"a") as stream:
        stream.write("P196_PREPARED_SOURCE_RECEIPT="+str((out/"receipt.json").resolve())+"\n")
        stream.write("P196_PREPARED_SOURCE_SHA256="+C.digest(receipt_raw)+"\n")
    print(json.dumps({"status":receipt["status"],"workflow_source_commit":workflow,
                      "checked_source_commit":prepared,"expected_main":current,
                      "checked_tree":predicted_tree,"source_receipt_sha256":C.digest(receipt_raw),
                      "refs_changed":False,"lean_calls":0,"catalog_invocations":0}),flush=True)

if __name__=="__main__":
    main()
