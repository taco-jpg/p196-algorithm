#!/usr/bin/env python3
"""Restore seven original prefix products and receipt files; execute no proofs."""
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
need(inputs["carriers"]=={},"No archive carrier is permitted for the prefix-only gate")

def git_bytes(commit,path):
    need(re.fullmatch(r"[0-9a-f]{40}",commit) is not None,"Immutable commit required")
    path=safe(path)
    probe=subprocess.run(["git","cat-file","-e",commit+":"+path],cwd=root,capture_output=True)
    if probe.returncode:
        subprocess.run(["git","fetch","--no-tags","--depth=1","origin",commit],cwd=root,check=True,timeout=180)
    return subprocess.check_output(["git","show",commit+":"+path],cwd=root)

receipt={"schema":"r93-exact-carrier-restoration-v1","restored":[],"raw_original_files":[],
         "native_proof_runs":0,"accepted_dependency_builds":0,"accepted_dependency_replays":0}
support_commit="fb856f8005a5c2441cf6958bbc979d2ed4a9aa3f"
support_root="reports/research/Serotine91FivePrefixControls/51688970200_1/"
raw_files=json.loads(r'''[{"path":"actual-files/P196/Agent104P620Witness/PrefixInverse.lean","bytes":10333,"sha256":"0a93622752fa22cf6c8de2efc8500dc313498d59831bb0e5381b3b351e0ab03e"},{"path":"actual-files/P196/Agent104P620Witness/PrefixInverse.olean","bytes":621872,"sha256":"d779a5706f135900b3e3020bfa39db83b1a95714706f1433af64befa24ed95cc"},{"path":"actual-files/P196/Agent104P620Witness/PrefixInverse.trace","bytes":1427,"sha256":"72eeecb87d084a2c3d7bd2158643fdc8a50019a8cc3fc5387d51305f02124389"},{"path":"actual-files/P196/Agent104P620Witness/PrefixCertificate.lean","bytes":7753,"sha256":"2b125b95c61604da41821eee4e58ce9a50f4039a7e43117a42194e6560adfca9"},{"path":"actual-files/P196/Agent104P620Witness/PrefixCertificate.olean","bytes":353120,"sha256":"3e3da072918e47138b09d3844b06d6d8945620805b5516a47c3ccdc1bcc11278"},{"path":"actual-files/P196/Agent104P620Witness/PrefixCertificate.trace","bytes":868,"sha256":"96393d7016d24c7c55325d32040f1747770d4fe8d5602702fd22687c5af28f5f"},{"path":"import-provenance/foundation-original/full92af-verification.json","bytes":4009636,"sha256":"8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"}]''')
need(len(raw_files)==7 and len({row["path"] for row in raw_files})==7,"Exact seven original prefix files required")
for row in raw_files:
    original_path=support_root+safe(row["path"])
    destination="imports/rank-frontier-original/"+safe(row["path"])
    data=git_bytes(support_commit,original_path);check(data,row)
    write_new(packet/safe(destination),data)
    receipt["raw_original_files"].append({"original_commit":support_commit,"original_path":original_path,
                                         "packet_path":destination,"bytes":row["bytes"],"sha256":row["sha256"]})
write_new(output/"restoration.json",(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode())
print(json.dumps(receipt,sort_keys=True))
