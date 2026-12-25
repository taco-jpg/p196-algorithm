#!/usr/bin/env python3
"""Restore the original accepted FourCases import carriers, without proof execution."""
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
need(set(inputs["carriers"])=={"C","NG","Growth"},"Exact original FourCases carrier scope required")
locations=json.loads(r'''{"C":{"commit":"c676e14b008db692e0f370d55ffe1f3684901f88","path":"research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51691842709-1/actual-evidence.tar.gz"},"NG":{"commit":"18cd77d522f6a0713b6b2f3a983017190e7a2af6","path":"research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51698651365-1/actual-evidence.tar.gz"},"Growth":{"commit":"5d1d4f86b26235e611229f7ca407f4a13301c358","path":"research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51701098532-1/actual-evidence.tar.gz"}}''')
receipt={"schema":"r93-exact-carrier-restoration-v1","restored":[],"native_proof_runs":0,
         "accepted_dependency_builds":0,"accepted_dependency_replays":0}
for name,origin in locations.items():
    commit,path=origin["commit"],safe(origin["path"])
    need(re.fullmatch(r"[0-9a-f]{40}",commit) is not None,"Immutable commit required")
    probe=subprocess.run(["git","cat-file","-e",commit+":"+path],cwd=root,capture_output=True)
    if probe.returncode:
        subprocess.run(["git","fetch","--no-tags","--depth=1","origin",commit],cwd=root,check=True,timeout=180)
    data=subprocess.check_output(["git","show",commit+":"+path],cwd=root)
    pin=inputs["carriers"][name];check(data,pin)
    write_new(output/safe(pin["path"]),data)
    receipt["restored"].append({"carrier":name,"original_commit":commit,"original_path":path,**pin})
write_new(output/"restoration.json",(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode())
print(json.dumps(receipt,sort_keys=True))
