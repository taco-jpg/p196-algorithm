#!/usr/bin/env python3
"""Copy exact original Spatial B failure text. No native or provider invocation."""
import hashlib
import json
import os
import pathlib

ORIGINAL_RUN = 52595860582
ORIGINAL_JOB = 162748882399
ORIGINAL_ARTIFACT = 18176616381
ORIGINAL_HEAD = "9f3132bfceeb37b2b39aa99ddb49eccdd1cd4d86"
MODULE = "P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial"
SOURCE = {"bytes":10991,"git_blob":"bcea600c185845e51859220601469846cf1edd91","sha256":"7adc2fe3edb3baf0219467f5d71234bd985cf5a477917881a9b2423bbe106185"}
AUDIT = {"bytes":5708,"git_blob":"41df0c0c518f3b76250bd18acec5bc10c38c4d38","sha256":"805216984fc14c971391575b547d5ed72db97c6b9d480838887c415663407f28"}

def identity(data):
    return {"bytes":len(data),
            "sha256":hashlib.sha256(data).hexdigest(),
            "git_blob":hashlib.sha1(("blob "+str(len(data))+"\0").encode()+data).hexdigest()}

def require(data, pin, label):
    actual = identity(data)
    if any(actual[k] != pin[k] for k in ("bytes","sha256","git_blob")):
        raise RuntimeError("Original identity mismatch: "+label)
    return actual

root = (pathlib.Path(os.environ["RUNNER_TEMP"])/"p196-spatial-original-data").resolve(strict=True)
out = pathlib.Path(os.environ["RUNNER_TEMP"])/"p196-spatial-text-custody"
out.mkdir(exist_ok=False)

def read(relative):
    path = root/relative
    resolved = path.resolve(strict=True)
    if path.is_symlink() or not resolved.is_relative_to(root) or not resolved.is_file():
        raise RuntimeError("Unsafe original member: "+relative)
    if resolved.stat().st_size > 8*1024*1024:
        raise RuntimeError("Unexpected text member size: "+relative)
    return resolved.read_bytes()

source = read("native/src/P196/Direct196Nongrowth/Earlier000NeutralFlatSpatial.lean")
audit = read("native/Audit.lean")
require(source,SOURCE,"selected source")
require(audit,AUDIT,"complete audit")
receipt_bytes = read("native/RESULT.json")
receipt = json.loads(receipt_bytes)
if receipt["module"] != MODULE or receipt["source_commit"] != ORIGINAL_HEAD:
    raise RuntimeError("Original native receipt identity mismatch")
for key,pin in (("source",SOURCE),("audit",AUDIT)):
    if any(receipt[key]["identity"][f] != pin[f] for f in ("bytes","sha256","git_blob")):
        raise RuntimeError("Receipt source/audit identity mismatch")
stages = receipt["stages"]
if len(stages) != 1 or stages[0]["stage"] != "compile" or stages[0]["returncode"] == 0:
    raise RuntimeError("Original compile-only failure boundary differs")
log = read("native/compile.log")
require(log,stages[0]["log"]["identity"],"original compiler log")
members = [("native/RESULT.json",receipt_bytes),("native/compile.log",log),
           ("native/compile.json",read("native/compile.json")),
           ("logs/existing-three-gate-driver.log",read("logs/existing-three-gate-driver.log"))]
if sum(len(data) for _,data in members) > 512*1024:
    raise RuntimeError("Text-only export exceeds fixed limit")
records = []
for relative,data in members:
    text = data.decode("utf-8")
    if text.encode("utf-8") != data:
        raise RuntimeError("UTF8 roundtrip differs")
    dest = out/relative
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_bytes(data)
    row = {"path":relative,"identity":identity(data),"text":text}
    records.append({k:v for k,v in row.items() if k!="text"})
    print("P196_ORIGINAL_DATA_TEXT "+json.dumps(row,ensure_ascii=True,sort_keys=True),flush=True)
manifest = {"schema":"p196.spatial-original-text-custody.v1",
            "original_run":ORIGINAL_RUN,"original_job":ORIGINAL_JOB,
            "original_artifact":ORIGINAL_ARTIFACT,"original_head":ORIGINAL_HEAD,
            "data_export_commit":os.environ["GITHUB_SHA"],
            "members":records,"native_calls":0,"provider_rebuilds":0,"provider_replays":0,
            "original_files_modified":0}
(out/"CUSTODY.json").write_text(json.dumps(manifest,indent=2)+"\n",encoding="utf-8")
print("P196_ORIGINAL_DATA_MANIFEST "+json.dumps(manifest,sort_keys=True),flush=True)
