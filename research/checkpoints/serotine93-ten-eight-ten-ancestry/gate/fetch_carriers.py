#!/usr/bin/env python3
"""Restore original accepted TAR/ZIP carriers, without any proof execution."""
import argparse,hashlib,io,json,pathlib,stat,subprocess,zipfile

def need(ok,message):
    if not ok:raise ValueError(message)
def safe(name):
    need(isinstance(name,str) and bool(name) and "\x00" not in name,"Empty or NUL path")
    p=pathlib.PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and "\\" not in name and str(p)==name,"Unsafe path")
    return name
def check(data,pin):
    need(type(pin["bytes"]) is int and len(data)==pin["bytes"],"Byte-length mismatch")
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
need(set(inputs["carriers"])=={"r93","r17","r17deps"},"Exact carrier scope required")
locations=json.loads(r'''{"r93":[{"commit":"957028ac1713106d6300bcc89da95cad467df59d","path":"research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence/run-51667098495-1/actual-evidence.tar.gz"}],"r17":[{"commit":"81647318e492c0746a16ef19b479d9db14fa73b0","path":"research/checkpoints/serotine10-000-adjacent-20261224/integration/ci51661914620/original-ci-artifact.zip.part01","bytes":8388606,"sha256":"9f23790afe8f702af9527c033b7d1cc7eff481c5a46e346f04eb8567b0b360d7"},{"commit":"81647318e492c0746a16ef19b479d9db14fa73b0","path":"research/checkpoints/serotine10-000-adjacent-20261224/integration/ci51661914620/original-ci-artifact.zip.part02","bytes":8035122,"sha256":"ee14fcda7e0c9c7cea38bef04cda824a8c3634e0277814f0aa6d240d66d58973"}]}''')
receipt={"schema":"r93-exact-carrier-restoration-v1","restored":[],"native_proof_runs":0}
for name,parts in locations.items():
    chunks=[]
    for part in parts:
        commit,path=part["commit"],safe(part["path"])
        probe=subprocess.run(["git","cat-file","-e",commit+":"+path],cwd=root,capture_output=True)
        if probe.returncode:
            subprocess.run(["git","fetch","--no-tags","--depth=1","origin",commit],cwd=root,check=True,timeout=180)
        data=subprocess.check_output(["git","show",commit+":"+path],cwd=root)
        if "bytes" in part:check(data,part)
        chunks.append(data)
    data=b"".join(chunks);pin=inputs["carriers"][name];check(data,pin)
    write_new(output/safe(pin["path"]),data)
    receipt["restored"].append({"carrier":name,"original_git_parts":parts,**pin})
nested_name="_temp/r17-original-dependency-products.zip"
outer=inputs["carriers"]["r17"];nested=inputs["carriers"]["r17deps"]
outer_data=(output/safe(outer["path"])).read_bytes();check(outer_data,outer)
with zipfile.ZipFile(io.BytesIO(outer_data),"r") as archive:
    matches=[item for item in archive.infolist() if item.filename==nested_name]
    need(len(matches)==1,"Missing or repeated original nested ZIP")
    item=matches[0]
    need(item.orig_filename==nested_name and not item.is_dir(),"Invalid original nested ZIP name")
    safe(nested_name)
    need(not (item.flag_bits & 1) and stat.S_IFMT(item.external_attr>>16) in {0,stat.S_IFREG},
         "Encrypted or nonregular original nested ZIP")
    need(item.compress_type in {zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED},"Unsupported original nested ZIP compression")
    need(type(nested["bytes"]) is int and item.file_size==nested["bytes"] and item.file_size<=256*1024**2,
         "Original nested ZIP size mismatch")
    with archive.open(item,"r") as stream:data=stream.read(item.file_size+1)
    check(data,nested)
write_new(output/safe(nested["path"]),data)
receipt["restored"].append({"carrier":"r17deps","original_outer_carrier":"r17","original_member":nested_name,**nested})
write_new(output/"restoration.json",(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode())
print(json.dumps(receipt,sort_keys=True))
