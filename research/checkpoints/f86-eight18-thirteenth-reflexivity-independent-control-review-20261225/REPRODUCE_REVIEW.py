#!/usr/bin/env python3
"""Reproduce only the independent DATA review; no candidate code is executed."""
import base64,gzip,hashlib,importlib.util,json,pathlib,sys
sys.dont_write_bytecode=True
if len(sys.argv)!=3:
    raise SystemExit("Usage: REPRODUCE_REVIEW.py CANDIDATE_PACKET OUTPUT_JSON")
root=pathlib.Path(__file__).resolve().parent
packet,out=map(pathlib.Path,sys.argv[1:])
def fingerprint(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def exact(raw,p):
    return all(fingerprint(raw)[k]==p[k] for k in ("bytes","sha256","git_blob_sha1"))
def decode(manifest):
    m=json.loads((root/manifest).read_bytes());encoded=(root/m["file"]).read_bytes()
    assert exact(encoded,m["encoded"]) and encoded.endswith(b"\n") and encoded.count(b"\n")==1
    compressed=base64.b64decode(encoded[:-1],validate=True)
    assert base64.b64encode(compressed)+b"\n"==encoded and exact(compressed,m["compressed"])
    raw=gzip.decompress(compressed)
    assert len(raw)==m["decompression_limit"] and exact(raw,m["raw"])
    return raw
git=json.loads(decode("GIT_INPUT_ENCODING.json"))
recipe=json.loads((packet/"REFLEXIVITY_DATA_INPUT_RECIPE.json").read_bytes())
files={n:(packet/n).read_bytes().decode("utf8") for n in recipe["whole_text_paths"]}
spec=importlib.util.spec_from_file_location("independent_data_checker",root/"INDEPENDENT_DATA_CHECKER.py")
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
pins=json.loads(files["gate_pins.json"]);rows=[]
for r in git["RAW_TREE"]["tree"]:
    if r["type"]=="blob":
        rows.append({"path":r["path"],"mode":r["mode"],"bytes":r["size"],"sha256":mod.fingerprint(files["gate_pins.json"])["sha256"] if r["path"]=="gate_pins.json" else pins["files"][r["path"]],"git_blob_sha1":r["sha"]})
rows.sort(key=lambda r:r["path"])
binary_name=json.loads(files["TWELFTH_ACCEPTED_COMPONENT.json"])["product_files"]["object"]
author=(packet/"REFLEXIVITY_DATA_CHECKS.json").read_bytes().decode("utf8")
report=mod.verify({"files":files,"rows":rows,"git":git,"binary":(packet/binary_name).read_bytes(),"author_reproduced":author})
raw=(json.dumps(report,indent=2,ensure_ascii=False)+"\n").encode()
out.write_bytes(raw)
expected=decode("DATA_REPORT_ENCODING.json")
same=raw==expected
print(json.dumps({"status":report["status"],"check_count":report["check_count"],"failed":report["failed"],"entire_report_byte_identical":same}))
sys.exit(bool(report["failed"]) or not same)
