#!/usr/bin/env python3
"""Only harden private accepted-object copies. Never runs Lean, a checker, or a controller."""
import hashlib,json,os,stat,sys
from pathlib import Path
def pin(p):
    b=Path(p).read_bytes()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def metadata(p):
    p=Path(p);s=p.lstat()
    return dict(path=str(p),device=s.st_dev,inode=s.st_ino,nlink=s.st_nlink,mode=oct(stat.S_IMODE(s.st_mode)),symlink=p.is_symlink(),**pin(p))
x=json.loads(Path(sys.argv[1]).read_text()); report=[]
for row in x["objects"]:
    p=Path(row["local"]["path"]);o=Path(row["origin"]["path"])
    before=metadata(p);origin_before=metadata(o)
    assert not p.is_symlink() and before["nlink"]==1
    assert (before["device"],before["inode"])!=(origin_before["device"],origin_before["inode"])
    assert all(before[k]==row["local"][k] for k in ("bytes","sha256","git_blob"))
    os.chmod(p,0o444)
    after=metadata(p);origin_after=metadata(o)
    assert after["mode"]=="0o444" and after["inode"]==before["inode"]
    assert all(after[k]==before[k] for k in ("bytes","sha256","git_blob"))
    assert all(origin_after[k]==origin_before[k] for k in ("device","inode","mode","bytes","sha256","git_blob"))
    report.append(dict(module=row["module"],before=before,after=after,origin_before=origin_before,origin_after=origin_after,origin_mutated=False))
targets=[dict(path=p,exists_or_symlink=os.path.lexists(p)) for p in x["target_outputs"]]
assert all(not r["exists_or_symlink"] for r in targets)
out={"schema":"support388-N1122-object-isolation-report-v1","status":"LOCAL_PRIVATE_OBJECT_COPIES_READ_ONLY_TARGETS_ABSENT","objects":report,"targets":targets,"new_target_inode":"NOT_CREATED; future outputs must be distinct from all accepted object inodes","controller_plan_source_audit_bytes_changed":False,"native":0,"controller_preflight_calls":0,"activation":None}
path=Path(sys.argv[1]).parent/"OBJECT_ISOLATION_REPORT.json"
with path.open("x") as f:f.write(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":out["status"],"report":pin(path)}))
