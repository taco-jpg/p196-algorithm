import json,hashlib,stat,sys,os
from pathlib import Path
allowed=[Path("/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-firstbit").resolve(),Path("/dev/shm/p196_2fda_native149/recovered153-cap-firstbit").resolve()]
def h(b):return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
envelope=Path(sys.argv[1]);x=json.loads(envelope.read_text());rows=[]
for e in x["files"]:
    p=Path(e["path"])
    assert p.is_absolute() and any(p.resolve().is_relative_to(r) for r in allowed)
    b=e["content"].encode("utf-8");assert h(b)==e["identity"]
    p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():
        assert p.is_file() and not p.is_symlink() and h(p.read_bytes())==e["identity"],("existing file mismatch",str(p))
        state="REUSED_EXACT"
    else:
        with p.open("xb") as f:f.write(b)
        state="CREATED_EXACT"
    if e.get("readonly"):p.chmod(0o444)
    s=p.stat();assert s.st_nlink==1 and h(p.read_bytes())==e["identity"]
    rows.append({"path":str(p),"identity":e["identity"],"status":state})
result={"schema":"FirstBitRecovery153.LiteralTransfer.v1","envelope_identity":h(envelope.read_bytes()),"files":rows,"byte_preserving":True}
rp=envelope.with_suffix(".receipt.json");rp.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"receipt":str(rp),"files":len(rows),"bytes":sum(r["identity"]["bytes"] for r in rows)}))
