#!/usr/bin/env python3
"""Restore original accepted WidthTwelve and ThreeStep imports without proof execution."""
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
need(inputs.get("schema")=="r93-archival-inputs-v1","Unbound carrier template; original acceptance bindings required")
need(set(inputs["carriers"])=={"widthtwelve","three_step"},"Exact original WidthTwelve and ThreeStep carrier scope required")
locations=json.loads(r'''{"widthtwelve":{"commit":"245152e01f5e1edd846b58370134aa6e99de6aef","path":"research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51706200342-1/actual-evidence.tar.gz"},"three_step":{"commit":"6a90353be304a53f2b799a6dd7a636b21f1dddb8","path":"research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51681890825-1/actual-evidence.tar.gz"}}''')
need(all(isinstance(o.get("commit"),str) and re.fullmatch(r"[0-9a-f]{40}",o["commit"]) is not None and isinstance(o.get("path"),str) and bool(o["path"]) for o in locations.values()),"Pending original carrier origin bindings")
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
