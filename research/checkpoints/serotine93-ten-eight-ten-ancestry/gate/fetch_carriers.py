#!/usr/bin/env python3
"""Restore the original IncomingNineNine carrier and original proof reports."""
import argparse,hashlib,json,pathlib,re,subprocess

def need(ok,message):
    if not ok:raise ValueError(message)
def safe(name):
    need(isinstance(name,str) and bool(name) and "\x00" not in name,"Empty or NUL path")
    p=pathlib.PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and "\\" not in name and str(p)==name,"Unsafe path")
    return name
def check(data,pin):
    need(type(pin["bytes"]) is int and len(data)==pin["bytes"] and len(data)<=256*1024**2,"Byte-length mismatch")
    need(hashlib.sha256(data).hexdigest()==pin["sha256"],"SHA256 mismatch")
def write_new(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:f.write(data)

p=argparse.ArgumentParser()
p.add_argument("--packet",required=True)
p.add_argument("--output",required=True)
a=p.parse_args()
packet=pathlib.Path(a.packet).resolve()
output=pathlib.Path(a.output).resolve()
output.mkdir(parents=True,exist_ok=True)
root=pathlib.Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
inputs=json.loads((packet/"inputs.json").read_text())
need(set(inputs["carriers"])=={"r8"},"Exact original IncomingNineNine carrier scope required")

def original(commit,path):
    need(re.fullmatch(r"[0-9a-f]{40}",commit) is not None,"Immutable commit required")
    path=safe(path)
    probe=subprocess.run(["git","cat-file","-e",commit+":"+path],cwd=root,capture_output=True)
    if probe.returncode:
        subprocess.run(["git","fetch","--no-tags","--depth=1","origin",commit],cwd=root,check=True,timeout=180)
    return subprocess.check_output(["git","show",commit+":"+path],cwd=root)

receipt={"schema":"r93-exact-carrier-restoration-v1","restored":[],"original_reports":[],
         "native_proof_runs":0,"accepted_dependency_builds":0,"accepted_dependency_replays":0}
commit="e144857128c6b80a8397a1f5db9b47eec180bb42"
path="reports/research/Direct196NongrowthOverflow/accepted_import_cache.tar.gz"
data=original(commit,path)
pin=inputs["carriers"]["r8"];check(data,pin)
write_new(output/safe(pin["path"]),data)
receipt["restored"].append({"carrier":"r8","original_commit":commit,"original_path":path,**pin})

reports=json.loads(r'''[{"commit":"9b6afd2240fb235bf9ff966bdb6578127f187ee2","source":"reports/research/Direct196NongrowthOverflow/verification.json","target":"evidence/incoming-nine-nine-original-verification.json","bytes":816405,"sha256":"d9ba9b78782f7c414ab83437fcaf6ce872bbff3f35d76d8c00ce93cd23413241"},{"commit":"8f043050f1f954b3d049b0363a12082e3cc6f07e","source":"docs/audit/active_full_92af_verification.json","target":"evidence/original-92af-verification.json","bytes":4009636,"sha256":"8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"}]''')
for row in reports:
    data=original(row["commit"],row["source"]);check(data,row)
    write_new(packet/safe(row["target"]),data)
    receipt["original_reports"].append({"original_commit":row["commit"],
        "original_path":row["source"],"restored_path":row["target"],
        "bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()})
write_new(output/"restoration.json",(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode())
print(json.dumps(receipt,sort_keys=True))
