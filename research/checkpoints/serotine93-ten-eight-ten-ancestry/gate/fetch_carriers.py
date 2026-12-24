#!/usr/bin/env python3
"""Restore two exact original carriers for the ten accepted three-step ancestry imports."""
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
need(set(inputs["carriers"])=={"a","b"},"Exact original three-step ancestry carrier scope required")

def original(commit,path):
    need(re.fullmatch(r"[0-9a-f]{40}",commit) is not None,"Immutable commit required")
    path=safe(path)
    probe=subprocess.run(["git","cat-file","-e",commit+":"+path],cwd=root,capture_output=True)
    if probe.returncode:
        subprocess.run(["git","fetch","--no-tags","--depth=1","origin",commit],cwd=root,check=True,timeout=180)
    return subprocess.check_output(["git","show",commit+":"+path],cwd=root)

locations=json.loads(r'''{"b":{"commit":"212ede9e3dcace5ba6109e63aa8ed192ca63f455","path":"research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51678850647-1/actual-evidence.tar.gz"},"a":{"commit":"f0a295205c19858d59171580ecdc6ca7b688a787","path":"research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51679282797-1/actual-evidence.tar.gz"}}''')

receipt={"schema":"r93-exact-carrier-restoration-v1","restored":[],
         "native_proof_runs":0,"accepted_dependency_builds":0,"accepted_dependency_replays":0}
for name,origin in locations.items():
    data=original(origin["commit"],origin["path"])
    pin=inputs["carriers"][name];check(data,pin)
    write_new(output/safe(pin["path"]),data)
    receipt["restored"].append({"carrier":name,"original_commit":origin["commit"],
                               "original_path":origin["path"],**pin})
write_new(output/"restoration.json",(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode())
print(json.dumps(receipt,sort_keys=True))
