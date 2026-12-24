#!/usr/bin/env python3
"""Generate disjoint executable-row rank proof targets; no graph enumeration."""
from pathlib import Path
import json, hashlib
ROOT=Path(__file__).resolve().parent
DEST=ROOT/"sources"/"P196"/"UniformSixRelaxationProbe"
DEST.mkdir(parents=True,exist_ok=True)
COUNT=82308
SIZE=722
NS="UniformSixRelaxationProbe.StationaryTripleRankChecks"
header="import P196.UniformSixRelaxationProbe.StationaryTripleRankChecks\n\n"
settings="namespace "+NS+"\nopen P196.PackedRankData\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n\n"
files=[]
for k,start in enumerate(range(0,COUNT,SIZE)):
    n=min(SIZE,COUNT-start)
    module=f"StationaryTripleRankEdges{k:03d}"
    name=f"rows_{start}_{start+n}"
    s=header+settings
    s+=f"/-- Exact interval [{start}, {start+n}); no saved-edge completeness assumption. -/\n"
    s+=f"theorem {name} : ValidRange rowCheck {start} {n} := by\n"
    s+=f"  apply rangeCheck_sound rowCheck {start} {n}\n"
    s+="  decide +kernel\n\n"
    s+=f"#print axioms {name}\nend {NS}\n"
    p=DEST/(module+".lean");p.write_bytes(s.encode())
    files.append(dict(module="P196.UniformSixRelaxationProbe."+module,path=str(p.relative_to(ROOT)),start=start,count=n,endpoint=NS+"."+name,sha256=hashlib.sha256(s.encode()).hexdigest()))
imports="".join("import "+x["module"]+"\n" for x in files)
pieces=[]
def assemble(lo,hi):
    if hi-lo==1:
        x=files[lo];return x["start"],x["count"],"rows_"+str(x["start"])+"_"+str(x["start"]+x["count"])
    mid=(lo+hi)//2
    a,n,l=assemble(lo,mid);b,m,r=assemble(mid,hi)
    assert b==a+n
    name=f"joined_{a}_{a+n+m}"
    pieces.append(f"theorem {name} : ValidRange rowCheck {a} {n+m} :=\n  ValidRange.join rowCheck {a} {n} {m} {l} {r}\n")
    return a,n+m,name
a,n,name=assemble(0,len(files))
assert a==0 and n==COUNT
body=imports+"\n"+settings+"\n".join(pieces)
body+=f"\ntheorem all_rows_checked : ∀ i : Fin StationaryTripleRankData.count, rowCheck i.val = true :=\n  ValidRange.fin rowCheck {name}\n\n#print axioms all_rows_checked\nend {NS}\n"
p=DEST/"StationaryTripleRankEdgesAll.lean";p.write_bytes(body.encode())
manifest={"schema":1,"scope":"disjoint computedRow edge-rank implications only","source_data_blob":"b337b2891276594dc343116fd51a7847010977f3","check_source_blob":"6ba66368c64f85374d4f07667f512c62879f3220","count":COUNT,"block_size":SIZE,"blocks":files,"assembly":{"path":str(p.relative_to(ROOT)),"module":"P196.UniformSixRelaxationProbe.StationaryTripleRankEdgesAll","endpoint":NS+".all_rows_checked","sha256":hashlib.sha256(body.encode()).hexdigest()},"verification":"UNCOMPILED"}
(ROOT/"source_manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
print(json.dumps({"blocks":len(files),"ids":COUNT,"assembly":str(p),"source_bytes":sum((ROOT/x["path"]).stat().st_size for x in files)+p.stat().st_size}))
