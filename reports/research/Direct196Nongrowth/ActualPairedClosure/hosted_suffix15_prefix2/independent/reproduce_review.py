#!/usr/bin/env python3
"""Reassemble preserved DATA inputs and reproduce the exact independent report."""
import argparse
import base64
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path

def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}

def same(raw,expected):
    if pin(raw)!={k:expected[k] for k in ("bytes","sha256","git_blob")}:
        raise ValueError("Exact replay input pin differs")

if __name__=="__main__":
    ap=argparse.ArgumentParser();ap.add_argument("directory",type=Path);args=ap.parse_args();base=args.directory
    manifest=json.loads((base/"REPRODUCTION.json").read_text())
    for d in manifest["artifacts"]:
        same((base/d["file"]).read_bytes(),d)
    for name,packet in manifest["transport"]["packets"].items():
        encoded=b"".join((base/n).read_bytes() for n in packet["parts"]);same(encoded,packet["base64"])
        compressed=base64.b64decode(encoded,validate=True);same(compressed,packet["gzip"])
        raw=gzip.decompress(compressed);same(raw,packet["raw"]);(base/name).write_bytes(raw)
    path=base/"review_original.py"
    spec=importlib.util.spec_from_file_location("independent_original_data_review",path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    inputs=json.loads((base/"ORIGINAL_INPUTS.json").read_text())
    report=module.review(inputs);raw=(json.dumps(report,ensure_ascii=False,indent=2)+"\n").encode()
    same(raw,manifest["expected_report"])
    if raw!=(base/"REVIEW.json").read_bytes():raise ValueError("Whole independent report differs")
    result={"schema":"p196-suffix15-prefix2-data-reproduction-v1","status":"PASS_WHOLE_REPORT_BYTE_EXACT","report":pin(raw),"check_count":report["check_count"],"findings_count":report["findings_count"],"native_processes":0,"provider_original_requests":0,"fresh_binary_reads":0,"network_requests":0,"ref_actions":0}
    data=(json.dumps(result,ensure_ascii=False,indent=2)+"\n").encode();(base/"REPLAY_RESULT.json").write_bytes(data)
    print(json.dumps({**result,"replay_result":pin(data)}))
