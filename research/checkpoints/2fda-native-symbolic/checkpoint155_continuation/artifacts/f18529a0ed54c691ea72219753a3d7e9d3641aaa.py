from pathlib import Path
import hashlib,json,stat
BASE=Path("/dev/shm/p196_2fda_native149/orbit-correlation-peer155")
plan=json.loads((BASE/"physical-plan.json").read_text())
rows=[]
for entry in plan["files"]:
    p=Path(entry["path"])
    info=p.lstat()
    assert stat.S_ISREG(info.st_mode) and not p.is_symlink()
    assert stat.S_IMODE(info.st_mode)==0o444 and info.st_nlink==1
    data=p.read_bytes()
    actual={"blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),"sha256":hashlib.sha256(data).hexdigest(),"bytes":len(data)}
    assert actual==entry["expected"]
    rows.append({**entry,"actual":actual,"regular_file":True,"symlink":False,"mode":"0444","nlink":info.st_nlink,"exact":True})
result={"schema":"Orbit.CorrelationPeer.PhysicalReadback.v1","status":"PASS_READONLY_EXACT_FOUR_FILES","plan":plan,"files":rows,"proof_invocations":0,"object_decodes":0,"object_encodings":0,"parent_rebuilds":0}
raw=json.dumps(result,indent=2,ensure_ascii=False)+"\n"
(BASE/"physical-readback.json").write_text(raw)
print(raw,end="")
