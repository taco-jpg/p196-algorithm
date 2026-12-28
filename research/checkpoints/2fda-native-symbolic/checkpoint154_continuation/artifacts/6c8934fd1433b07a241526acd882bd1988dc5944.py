import json,hashlib,os,stat,shutil
from pathlib import Path
base=Path("/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-firstbit/recovery")
dest=Path("/dev/shm/p196_2fda_native149/recovered153-cap-firstbit")
plan=json.loads((base/"minimal-closure.json").read_text()); expected={r["module"]:r for r in plan["rows"]}
scan=json.loads((base/"durable-parent-scan.json").read_text())
def ident(p):
    b=Path(p).read_bytes()
    return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def put(src,dst,pin):
    assert ident(src)==pin,("source identity",str(src))
    dst.parent.mkdir(parents=True,exist_ok=True)
    if dst.exists():
        assert ident(dst)==pin and dst.is_file() and not dst.is_symlink(),("existing",str(dst))
        s=dst.stat();assert s.st_nlink==1 and not stat.S_IMODE(s.st_mode)&0o222
        return "existing_exact"
    with open(src,"rb") as f,open(dst,"xb") as g:shutil.copyfileobj(f,g)
    dst.chmod(0o444);s=dst.stat()
    assert ident(dst)==pin and s.st_nlink==1 and not stat.S_IMODE(s.st_mode)&0o222
    return "independent_readonly_copy"
rows=[]
for row in scan["rows"]:
    if not row["matches"]:continue
    r=expected[row["module"]]
    matches=sorted(row["matches"],key=lambda x:("/exact38/" not in x["path"],x["path"]))
    src=Path(matches[0]["path"]);rel=Path(*r["module"].split("."))
    obj=dest/"lib"/rel.with_suffix(".olean")
    outcome=put(src,obj,r["object"])
    s=str(src).replace("/objects/","/sources/").replace(".olean",".lean")
    source=None
    if Path(s).is_file() and ident(s)==r["source"]:
        q=dest/"sources"/rel.with_suffix(".lean")
        source={"from":s,"path":str(q),"identity":r["source"],"operation":put(s,q,r["source"])}
    rows.append({"module":r["module"],"object":{"from":str(src),"path":str(obj),"identity":r["object"],"operation":outcome},"source":source})
receipt={"schema":"FirstBitRecovery153.SurvivingCopies.v1","status":"EXACT_READONLY_COPIES_ONLY","rows":rows,"counts":{"objects":len(rows),"sources":sum(r["source"] is not None for r in rows)},"operations":{"proof_invocations":0,"decodes":0,"encodes":0},"original_sources_modified":False}
(base/"surviving-copy-receipt.json").write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+"\n")
print(json.dumps({"receipt":str(base/"surviving-copy-receipt.json"),"counts":receipt["counts"],"destination":str(dest)}))

