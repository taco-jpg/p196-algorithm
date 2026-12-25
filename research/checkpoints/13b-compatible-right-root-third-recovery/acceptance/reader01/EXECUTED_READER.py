import os, json, hashlib, zipfile, stat
from pathlib import Path, PurePosixPath

ROOT=Path("/workspace/scratch/13b237540e65/p196_cap_right_third_intake")
ZIP=ROOT/"P196_CompatibleRightRootThird_Original_51733177748.zip"
EXPECTED_SHA="9faf8fdacf0478629a8d6e96027fdc5574de718a380bbede443a838a4c90cec4"
EXPECTED_BYTES=1415027

def durable_new(p, data):
    if isinstance(data,str): data=data.encode("utf-8")
    with open(p,"xb") as f:
        f.write(data); f.flush(); os.fsync(f.fileno())
def json_text(x): return json.dumps(x,ensure_ascii=False,separators=(",",":"))+"\n"
def sync_dir(p):
    fd=os.open(p,os.O_RDONLY)
    try: os.fsync(fd)
    finally: os.close(fd)

durable_new(ROOT/"INTAKE_STARTED.json",json_text({"schema":"p196-original-byte-intake-intent-v1","run_id":51733177748,"job_id":159926689236,"artifact_id":17828840006,"status":"STARTED_FIRST_MEMBER_PASS_NO_RETRY","source_functions_executed":0,"queries":0,"compiler_calls":0}))
sync_dir(ROOT)
raw_sha=hashlib.sha256()
with open(ZIP,"rb") as f:
    for b in iter(lambda:f.read(1048576),b""): raw_sha.update(b)
assert raw_sha.hexdigest()==EXPECTED_SHA,"original ZIP digest"
assert ZIP.stat().st_size==EXPECTED_BYTES,"original ZIP byte size"
out=ROOT/"original"
out.mkdir()
members=[]; names=set()
with zipfile.ZipFile(ZIP,"r") as z:
    for info in z.infolist():
        name=info.filename
        p=PurePosixPath(name)
        assert name not in names,"duplicate member"
        names.add(name)
        assert not p.is_absolute() and ".." not in p.parts and "\\" not in name and name and "\x00" not in name,"unsafe member path"
        mode=info.external_attr>>16
        assert not stat.S_ISLNK(mode),"unexpected symlink member"
        dest=out.joinpath(*p.parts)
        if info.is_dir():
            dest.mkdir(parents=True,exist_ok=True)
            members.append({"path":name,"directory":True,"bytes":0,"compressed_bytes":info.compress_size,"crc32":info.CRC})
            continue
        data=z.read(info)
        assert len(data)==info.file_size,"member byte length"
        dest.parent.mkdir(parents=True,exist_ok=True)
        durable_new(dest,data)
        members.append({"path":name,"directory":False,"bytes":len(data),"compressed_bytes":info.compress_size,"crc32":info.CRC,"sha256":hashlib.sha256(data).hexdigest()})
inv={"schema":"p196-original-zip-member-inventory-v1","run_id":51733177748,"job_id":159926689236,"artifact_id":17828840006,"zip_sha256":raw_sha.hexdigest(),"zip_bytes":ZIP.stat().st_size,"member_count":len(members),"files":members,"member_passes":1,"source_functions_executed":0,"queries":0,"compiler_calls":0}
text=json_text(inv);durable_new(ROOT/"MEMBER_INVENTORY.json",text)
receipt={"status":"FIRST_ORIGINAL_MEMBER_PASS_COMPLETE","member_count":len(members),"file_count":sum(not x["directory"] for x in members),"inventory_sha256":hashlib.sha256(text.encode()).hexdigest(),"original_directory":str(out),"zip_sha256":raw_sha.hexdigest(),"zip_bytes":ZIP.stat().st_size,"source_functions_executed":0,"queries":0,"compiler_calls":0}
durable_new(ROOT/"INTAKE_MEMBER_PASS_COMPLETE.json",json_text(receipt));sync_dir(ROOT)
print(json_text(receipt),end="")
print(json_text({"member_paths":[x["path"] for x in members]}),end="")

