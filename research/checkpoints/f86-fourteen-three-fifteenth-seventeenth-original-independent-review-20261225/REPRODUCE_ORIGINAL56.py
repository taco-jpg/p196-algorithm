#!/usr/bin/env python3
"""Reproduce only the independent DATA verifier from a complete saved packet."""
import base64, gzip, hashlib, json, runpy, sys
from pathlib import Path, PurePosixPath

def pin(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
            "git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def unique(rows):
    d={}
    for k,v in rows:
        if k in d:raise ValueError("Duplicate key: "+k)
        d[k]=v
    return d
def parse(b):return json.loads(b.decode(),object_pairs_hook=unique)
def safe(name):
    if (not isinstance(name,str) or not name or str(PurePosixPath(name))!=name or name.startswith("/")
        or "\\" in name or ":" in name or any(x in ("",".","..") for x in name.split("/"))
        or any(x.upper()=="TRANSFER_PRIVATE.JSON" for x in name.split("/"))):
        raise ValueError("Unsafe DATA path")
    return name
def regular(path):
    if path.is_symlink() or not path.is_file():raise ValueError("Not regular: "+str(path))
    return path.read_bytes()
def match(data,wanted):
    x=pin(data)
    if any(x[k]!=wanted[k] for k in x):raise ValueError("Complete DATA identity mismatch")
    return x
def main():
    if len(sys.argv)!=4:raise SystemExit("usage: REPRODUCE_ORIGINAL56.py REVIEW_PACKET ORIGINAL_CUSTODY OUTPUT_DIRECTORY")
    packet,custody,out=[Path(x).resolve() for x in sys.argv[1:]]
    if out in (packet,custody):raise ValueError("Use a separate output directory")
    out.mkdir(parents=True,exist_ok=True)
    transport=parse(regular(packet/"DATA_TRANSPORT.json"))
    decoded={}
    for label,spec in transport["items"].items():
        strings=[]
        for row in spec["parts"]:
            b=regular(packet/safe(row["file"]));match(b,row)
            if not b.endswith(b"\n") or b"\n" in b[:-1] or b"\r" in b:raise ValueError("Part LF format")
            strings.append(b[:-1])
        encoded=b"".join(strings)
        if len(encoded)!=spec["canonical_base64_characters"]:raise ValueError("Base64 extent")
        compressed=base64.b64decode(encoded,validate=True)
        if base64.b64encode(compressed)!=encoded:raise ValueError("Noncanonical base64")
        match(compressed,spec["compressed"])
        data=gzip.decompress(compressed);match(data,spec["decoded"])
        decoded[label]=data
        (out/safe(spec["decoded_file"])).write_bytes(data)
    context=parse(decoded["context"])
    bindings=parse(regular(packet/"REPRODUCTION_INPUT_BINDINGS.json"))
    expected={r["file"]:r for r in bindings["files"]}
    if set(context["files"])!=set(expected) or len(expected)!=45:raise ValueError("Exact context body set")
    work=out/"context";work.mkdir(exist_ok=True)
    for name,text in context["files"].items():
        safe(name)
        data=text.encode();match(data,expected[name])
        target=work/name;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(data)
    current=regular(packet/"VERIFY_ORIGINAL56.py")
    review=parse(regular(packet/"INDEPENDENT_ORIGINAL_DATA_REVIEW.json"))
    match(current,review["independent_data_verification"]["checker"])
    delta=parse(regular(packet/"history/VERIFIER_SELECTOR_CORRECTION.json"))
    if hashlib.sha256(current).hexdigest()!=delta["after_sha256"]:raise ValueError("Current checker delta identity")
    restored=current.decode()
    for group in reversed(delta["groups"]):
        if restored.count(group["after"])!=1:raise ValueError("Unique inverse span")
        restored=restored.replace(group["after"],group["before"],1)
    old=regular(packet/"history/INITIAL_VERIFY_ORIGINAL56.py")
    if restored.encode()!=old or hashlib.sha256(old).hexdigest()!=delta["before_sha256"]:raise ValueError("Whole initial checker inverse")
    initial=parse(decoded["initial_report"])
    if initial["check_count"]!=23835 or initial["failed"]!=6:raise ValueError("Initial failed DATA retained")
    results=out/"reproduced";results.mkdir(exist_ok=True)
    argv=sys.argv[:]
    sys.argv=[str(packet/"VERIFY_ORIGINAL56.py"),str(work),str(custody),str(results)]
    try:
        try:runpy.run_path(str(packet/"VERIFY_ORIGINAL56.py"),run_name="__main__")
        except SystemExit as exc:
            if exc.code not in (None,0):raise
    finally:sys.argv=argv
    comparisons={"INDEPENDENT_DATA_REPORT.json":decoded["current_report"],
                 "INDEPENDENT_DERIVED_EVIDENCE.json":decoded["derived"],
                 "WHOLE_INPUT_READS.json":regular(packet/"WHOLE_INPUT_READS.json")}
    for name,expected_bytes in comparisons.items():
        if regular(results/name)!=expected_bytes:raise ValueError("Whole reproduction differs: "+name)
    result={"schema":1,"status":"PASS_EXACT_ORIGINAL56_DATA_REPRODUCTION",
            "checks":23835,"failed":0,"context_bodies":45,"initial_checker_inverse":True,
            "full_current_outputs_byte_identical":True,"original_requests":0,"native_execution":0}
    (out/"REPRODUCTION_RESULT.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))
if __name__=="__main__":main()
