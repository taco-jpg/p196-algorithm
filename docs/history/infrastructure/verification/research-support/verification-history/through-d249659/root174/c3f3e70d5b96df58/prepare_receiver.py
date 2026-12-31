#!/usr/bin/env python3
"""Verify and stage an unactivated late333 context. No provider download or native launch."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import time

def need(ok,message):
    if not ok:
        raise RuntimeError(message)

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def safe_file(root,relative):
    p=Path(relative)
    need(not p.is_absolute() and all(x not in ("",".","..") for x in p.parts),"unsafe path")
    cursor=root
    for part in p.parts:
        cursor=cursor/part
        need(not cursor.is_symlink(),"symlink input")
    need(cursor.is_file(),"missing input: "+relative)
    return cursor

def write_new(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:
        f.write(raw)
        f.flush()
        os.fsync(f.fileno())

def main():
    a=argparse.ArgumentParser()
    a.add_argument("--packet",type=Path,required=True)
    a.add_argument("--manifest-sha256",required=True)
    a.add_argument("--stage-root",type=Path)
    args=a.parse_args()
    root=args.packet.resolve(strict=True)
    raw=safe_file(root,"MANIFEST.json").read_bytes()
    need(hashlib.sha256(raw).hexdigest()==args.manifest_sha256,"unapproved manifest")
    manifest=json.loads(raw)
    need(manifest["status"]=="UNACTIVATED_SOURCE_ONLY_PYTHON_TESTS_REQUIRED","wrong packet status")
    need(manifest["provider_count"]==26 and manifest["target_count"]==1,"wrong scope")
    files=manifest["files"]
    need(len({r["name"] for r in files})==len(files),"duplicate input name")
    observations=[]
    for row in files:
        p=safe_file(root,row["name"])
        body=p.read_bytes()
        need(pin(body)==row["pin"],"exact input mismatch: "+row["name"])
        observations.append({"name":row["name"],"pin":row["pin"]})
    config=json.loads((root/"CONFIG.unactivated.json").read_text())
    need(config["enabled"] is False and config["task"] is None and
         config["current_control_review_pin"] is None,"preparation cannot enable native")
    specification=importlib.util.spec_from_file_location("late333_receiver",root/"HOSTED_RUNNER.py")
    receiver=importlib.util.module_from_spec(specification)
    specification.loader.exec_module(receiver)
    closure=json.loads((root/"CLOSED_ACCEPTED_OBJECT_MANIFEST.json").read_text())
    plan=json.loads((root/"SELECTED26_DEPENDENCY_PLAN.json").read_text())
    receiver.validate_closed_manifest(closure,plan)
    started=time.monotonic_ns()
    env={k:os.environ[k] for k in ("PATH","LANG","LC_ALL","HOME","TMPDIR","SYSTEMROOT") if k in os.environ}
    result=subprocess.run([sys.executable,"-I",str(root/"test_receiver_context.py")],
                          cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                          timeout=60,check=False)
    need(len(result.stdout)<=1024*1024,"unexpected test output size")
    report={"schema":"p196.late333.receiver.pure-preparation.v1",
            "status":"PASS_PURE_PREPARATION_UNACTIVATED" if result.returncode==0 else "FAILED_PURE_TESTS",
            "manifest_sha256":args.manifest_sha256,"inputs":observations,
            "test_exit_code":result.returncode,"test_output_pin":pin(result.stdout),
            "test_elapsed_ns":time.monotonic_ns()-started,"native_actions":0,
            "provider_downloads":0,"provider_builds":0,"provider_replays":0}
    if args.stage_root is not None:
        output=args.stage_root
        output.mkdir(parents=True,exist_ok=False)
        write_new(output/"evidence/PREPARATION_TESTS.log",result.stdout)
        write_new(output/"evidence/PREPARATION.json",(json.dumps(report,indent=2)+"\n").encode())
    need(result.returncode==0,"mandatory pure tests failed; no native context is ready")
    if args.stage_root is not None:
        bindings={"CONFIG.unactivated.json":"ACTIVATION.json",
                  "CLOSED_ACCEPTED_OBJECT_MANIFEST.json":"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",
                  "SELECTED26_DEPENDENCY_PLAN.json":"SELECTED26_DEPENDENCY_PLAN.json",
                  "CURRENT_SOURCE_REVIEW.json":"CURRENT_SOURCE_REVIEW.json",
                  "ACCEPTED1038.json":"ACCEPTED1038.json",
                  "CONSUMED710.json":"CONSUMED710.json"}
        for source,destination in bindings.items():
            write_new(output/"evidence/control"/destination,(root/source).read_bytes())
        write_new(output/"evidence/control/PREPARATION_BOOTSTRAP.json",
                  (json.dumps({"started_monotonic_ns":time.monotonic_ns(),
                               "status":"UNACTIVATED_ONLY",
                               "packet_manifest_sha256":args.manifest_sha256})+"\n").encode())
    print(json.dumps(report,sort_keys=True))

if __name__=="__main__":
    main()
