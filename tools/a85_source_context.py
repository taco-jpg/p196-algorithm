#!/usr/bin/env python3
"""Bind a freshly prepared checkout to its original workflow and exact main base."""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

PREFIX="calculation/direct196_odd_overflow_5c8c"
PLAN=PREFIX+"/publication/lease_publication_plan.json"
RETIREMENT=".github/workflows/retire-consolidated-branches.yml"
RETIREMENT_QUEUED_BLOB="b7fe9b9ee8d8a5172df2b815610e3b80b46df347"
HISTORY={"docs/history/BRANCH_CONSOLIDATION_2026-12-24.md",
         "docs/history/branch-consolidation-2026-12-24.json"}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def git(root, *args):
    return subprocess.check_output(["git",*args],cwd=root,stderr=subprocess.STDOUT,timeout=45)

def paths(root, left, right):
    return set(filter(None,git(root,"diff","--name-only","-z",left,right).decode().split("\0")))

def read_json(root, source, path):
    return json.loads(git(root,"show",source+":"+path))

def expected_plan(original, workflow, main, tree, intervening):
    answer=dict(original)
    answer.update(expected_main=main,expected_main_tree=tree,
                  workflow_source_commit=workflow,prepared_after_serialization=True,
                  intervening_main_paths=sorted(intervening),no_intervening_owned_overlap=True)
    return answer

def validate_header(receipt, environment):
    require(receipt["status"]=="PREPARED_IMMUTABLE_SOURCE","unaccepted source preparation")
    require(receipt["workflow_source_commit"]==environment["GITHUB_SHA"],
            "original workflow source differs")
    require(str(receipt["run_id"])==environment["GITHUB_RUN_ID"]
            and str(receipt["run_attempt"])==environment["GITHUB_RUN_ATTEMPT"],
            "prepared source belongs to another run")
    for name in ("workflow_source_commit","checked_source_commit","checked_tree",
                 "expected_main","expected_main_tree"):
        require(re.fullmatch(r"[0-9a-f]{40}",receipt[name]) is not None,
                "invalid immutable object identity")
    require(receipt["refs_changed"] is False and receipt["lean_calls"]==0,
            "source preparation cannot claim a ref update or proof run")

def verify_tree_context(root, workflow, source, main, main_tree, original, outputs):
    require(git(root,"show","-s","--format=%P",source).decode().strip().split()==[main,workflow],
            "prepared commit must preserve both exact parents")
    require(git(root,"rev-parse",main+"^{tree}").decode().strip()==main_tree,
            "fresh main tree differs")
    git(root,"merge-base","--is-ancestor",original["expected_main"],main)
    intervening=paths(root,original["expected_main"],main)
    allowed=set(outputs)|HISTORY|{RETIREMENT}
    require(intervening<=allowed,"unreviewed current-main source change")
    require(git(root,"rev-parse",main+":"+RETIREMENT).decode().strip()==RETIREMENT_QUEUED_BLOB,
            "reviewed shared-queue correction must already be installed")
    owned=set(original["owned_paths"])
    require(not (intervening & owned),"current main overlaps the frozen overlay")
    original_delta=paths(root,original["expected_main"],workflow)
    require(original_delta<=owned and not (original_delta & set(outputs)),
            "unreviewed source overlay or copied generated outputs")
    require(paths(root,main,source)==original_delta,"prepared overlay path set differs")
    for path in sorted(original_delta-{PLAN}):
        require(git(root,"ls-tree",source,"--",path)==git(root,"ls-tree",workflow,"--",path),
                "frozen overlay bytes changed: "+path)
    actual=read_json(root,source,PLAN)
    wanted=expected_plan(original,workflow,main,main_tree,intervening)
    require(actual==wanted,"prepared plan changes more than the exact current-main binding")
    return actual

def checked_source(root, environment=None):
    environment=os.environ if environment is None else environment
    workflow=environment["GITHUB_SHA"]
    declared=environment.get("P196_PREPARED_SOURCE_RECEIPT")
    if declared is None:
        return workflow
    root=Path(root).resolve()
    expected=(Path(environment["RUNNER_TEMP"])/"direct196-source-preparation"/"receipt.json").resolve()
    require(Path(declared).resolve()==expected and not expected.is_relative_to(root),
            "source receipt must be the fixed external preparation artifact")
    raw=expected.read_bytes()
    require(digest(raw)==environment["P196_PREPARED_SOURCE_SHA256"],"source receipt bytes differ")
    receipt=json.loads(raw)
    validate_header(receipt,environment)
    source=receipt["checked_source_commit"]
    require(git(root,"rev-parse","HEAD").decode().strip()==source,"wrong prepared checkout")
    require(git(root,"rev-parse","HEAD^{tree}").decode().strip()==receipt["checked_tree"],
            "prepared source tree differs")
    original=read_json(root,workflow,PLAN)
    from research_catalog import OUTPUTS
    actual=verify_tree_context(root,workflow,source,receipt["expected_main"],
                              receipt["expected_main_tree"],original,OUTPUTS)
    require(digest(git(root,"show",source+":"+PLAN))==receipt["prepared_plan_sha256"],
            "prepared plan receipt differs")
    require(actual["checked_input_sha256"]==original["checked_input_sha256"],
            "reviewed source hashes cannot be refreshed during preparation")
    return source
