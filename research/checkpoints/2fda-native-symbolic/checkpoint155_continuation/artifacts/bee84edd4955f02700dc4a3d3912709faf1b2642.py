#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,stat
ROOT=Path("/dev/shm/p196_2fda_native149/recovered154-orbit-firstbit-peer")
def pin(b):
    return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
plan=json.loads((ROOT/"physical-plan.json").read_text())
rows=[]
for e in plan["entries"]:
    p=Path(e["path"]); info=p.lstat(); observed=pin(p.read_bytes())
    row=dict(e,observed=observed,regular=stat.S_ISREG(info.st_mode),symlink=p.is_symlink(),readonly=stat.S_IMODE(info.st_mode)==0o444,single_link=info.st_nlink==1)
    row["pass"]=observed==e["expected"] and row["regular"] and not row["symlink"] and row["readonly"] and row["single_link"]
    rows.append(row)
out={"schema":"p196.orbit.FirstBit.bounded-current-physical-readback.v1","reviewer":"/root/orbit_route","status":"PASS" if all(r["pass"] for r in rows) else "FAIL","plan":pin((ROOT/"physical-plan.json").read_bytes()),"driver":pin(Path(__file__).read_bytes()),"records":rows,"counts":{"files":len(rows),"identity_checks":len(rows),"regular_readonly_independent_checks":len(rows),"proof_invocations":0,"object_decodes":0,"object_encodings":0,"source_changes":0},"scope":plan["scope"]}
raw=json.dumps(out,indent=2)+"\n"
(ROOT/"physical-readback.json").write_text(raw)
print(raw)
assert out["status"]=="PASS"
